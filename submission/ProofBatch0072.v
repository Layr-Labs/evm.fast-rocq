From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0023 ProofBatch0012 ProofBatch0042 ProofBatch0006 ProofBatch0013 ProofBatch0014 ProofBatch0016 ProofBatch0015 ProofBatch0038 ProofBatch0037 ProofBatch0034 ProofBatch0043 ProofBatch0028 ProofBatch0009 ProofBatch0046 ProofBatch0053 ProofBatch0044 ProofBatch0022 ProofBatch0018 ProofBatch0054 ProofBatch0067 ProofBatch0051 ProofBatch0047 ProofBatch0063 ProofBatch0069 ProofBatch0011 ProofBatch0001 ProofBatch0003 ProofBatch0045 ProofBatch0060 ProofBatch0057 ProofBatch0036 ProofBatch0068 ProofBatch0035 ProofBatch0024 ProofBatch0055 ProofBatch0058 ProofBatch0056 ProofBatch0007 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0026 ProofBatch0031 ProofBatch0025 ProofBatch0032 ProofBatch0033 ProofBatch0039 ProofBatch0059 ProofBatch0049 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0027 ProofBatch0041 ProofBatch0019 ProofBatch0061 ProofBatch0071 ProofBatch0065 ProofBatch0064 ProofBatch0070 ProofBatch0066.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.

Module Qi4.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL.
Import QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad QJ Qaf Qbl.
Import QcG QkH QbJ Qg0 Qai QbG QG Qg7 QfO Qcg Qaa.
Import Qlf QlQ QlR QiA QfJ Qdk QcD Qc9 Qds Qlh Qh3.
Import Qi5 Qac Qda Qf4 QiE QaS QhT Qfu QlS QhU QdK Qlx.
Import QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2.
Import Qaq QfL QbT Qdp QY Qd0 QaI QmB Qea Qki QgP Qja.
Import QlD Qmi Qk3 Qjd QkU QiL Qh6 QXM QXj Qli QI7 Q3S.
Import QkA Qco QaQY QaO.
Import QdR QaT QbI QkP Qaw Qlm Qbb QaB QaX QhD QaQl.
Import QaRJ Qah Qgt QeB QaRA Qeb Qaym QLU Qbm Qa9 Qar.
Import Qbx Qa4 QwO QaG QbM Qbn QjS Qe0 Qk2 Qfv QaOB QaJK.
Import Qc2 QfZ Qav Qpi Qbc QbN Q5e QcE Qf2 QaY Q3T QmM.
Import Qd3 QrJ Q94 Qak Qkr Qqq QfB Qbs Q23 Qe4 Qam Q3n.
Import Qdr Qbw QapV Qazj QM0 Qab QaHT Qew Q21 QaDm Qvd.
Import Qax Qbi QaQ1 Qao Qch QzP QaJI QDf QaJJ QaII QaNS QKs.
Import Q9o QaC2 Qcd QasJ Qs5 QKy QaM QaHV QaDK Qmy Qsz QaCc.
Import Qjc Qoi QeE QV0 Qbf ProtectedGlobal QeS QmZ QhP QbP Qhp.
Import Qll Qio Qjs Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI.
Import Qay Qb3 Qh2 QeK QdQ Qhj Ql6 Qkk QnR Qmg Qfx.
Import Qdz Qm0 Qap QoA Qo1 QfI Qa0 QcJ Qnm Qlt Qjl.
Import Qa7 Qfe Qoo Qog Qna QoO QoN QpC QoP QoV Qoe.
Import QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1 QnI.
Import Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt.
Import Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR Qk0.
Import QiB QaN QcA Qcu Qf9 QfE Qrv Qbt QbU Qpw Qn3 Qp3.
Import Qa8 QMi QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv Qde.
Import QxU QBB QCl QBU QlA Qct Qb0 Qg1 QRB Qiz QaH QiG.
Import QIJ QnG QNn QSp QSB QwR QQq QrA QDS Qti QO7 QRU.
Import QRf QPj QS5 Qr1 QSS QiZ QJW Q51 QsL Qauh.
Import Q75 Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK Qfo Qei QagD QLZ QaZ QbB.
Import QtH Qag8 Q0O Qaad QUh QafY Qgn QFe Qo2 Q66 Qapl QmG.
Import QabT QWF Qaqh QbD QdV Qzl QfT QcT QpO Qpn QkX.
Import Qtc QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev.
Import Qd4 QcF Q34 Q4Y QGp Qfp Q4r QjW Q0c Q5b Qaat Qjb.
Import QbW Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).

 
Definition YCY {F}(s:state 64 F)hp buf(owns:word 64->N->Prop):=
exists r,FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv r)) /\Yas r=60 /\
Yay s hp r /\Yat(YtV owns buf)r.
Definition YaHM {F}(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=
exists hp,Yo s hp /\aligned 3 hp /\w2n h0<=w2n hp<=w2n Yy /\YCY s hp buf owns.
Definition Yb0 {F}(owns:word 64->N->Prop)(s t:state 64 F):=
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.

Lemma Ycpi {F} h0 buf owns(s t:state 64 F):
Yl t=Yl s ->YaHM h0 buf owns s ->YaHM h0 buf owns t.
Proof.
intros Fr(hp & H & A & Rg & r & G & W & (L & Wd & Wide & C) & Ap).
exists hp;split;[change(Yo(Yl t)hp);rewrite Fr;exact H|split;[exact A|split;[exact Rg|]]].
exists r;split;[change(FLOOKUP(globals(Yl t))(Yae true)=Some(ValWord(Yv r)));rewrite Fr;exact G|].
split;[exact W|split;[|exact Ap]].
split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes r)_ C(N.le_refl _)Wd eq_refl).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Fr;reflexivity.
- change(be(Yl t)=be(Yl s));rewrite Fr;reflexivity.
- intros b n cell _ _;change(memory(Yl t)cell=memory(Yl s)cell);rewrite Fr;reflexivity.
Qed.

 



Example storage_allocation_keeps_index:
forallb(Qah.entry_ok(Yae true)YL2)(functions guestAst)=true /\
keeps_key(Yae true)YL2(Yhh true)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example storage_set_heap_observer:
forallb(YaE YF5 QiB.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YhcL {F}(initial s en:state 64 F):
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yhh true)s ->
Yf4 s ->reached(Yhh true)s setter en ->Yf4 en.
Proof.
intros M Base Root Range At.
assert(Rel:YWD(Yhh true)s 0).
{ intros p u args body ls sh w R;exact(YuT initial M Base p u args body ls sh w(Yn _ _ _ _ _ _ Root R)). }
refine(Yarf(Yhh true)s 0(YN _ _(proj1 M)_ _ Root)
(eq_trans(YOq _ _ _ _ Root)Base)Rel YF5 storage_set_heap_observer Range ltac:(reflexivity)setter en At eq_refl(N.le_0_l _)).
Qed.

Section Live.
Context {F:Type}(initial:state 64 F)(root:prog 64)(start:state 64 F)(h0 buf:word 64)(owns:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial root start.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YS b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Reader:forall(vs:list(panSem.v 64))b ls rt(u v:state 64 F)val,lookup_code Yi(strlit "get_pre_tx_storage")vs=Some(b,(ls,rt)) ->
reached root start b u ->evaluate(b,u)=(Some(panSem.Return val),v) ->YaHM h0 buf owns u ->
YaHM h0 buf owns v /\Yb0 owns u v.

Definition YeGb p:=forall(s t:state 64 F)rv,reached root start p s ->Ya s(strlit "kb")buf ->
YaHM h0 buf owns s ->evaluate(p,s)=(Some(panSem.Return rv),t) ->YaHM h0 buf owns t /\Yb0 owns s t.

Lemma YeeE:w2n buf+64<=dimword 64.
Proof. pose proof(w2n_lt h0);lia. Qed.




Lemma YdEm:YeGb(Yhh true).
Proof.
intros s t rv At K Live Run.
pose proof(Yn _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp & H & A & (Lo & Max) & r & Name & Width & Ready & Apart).
destruct(Ydk3 true s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(Ycg8 true s en C Site)as(tab & key & val & Table & T & Kk & V).
rewrite(proj2(Yam _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as <-.
pose proof(YdkY true s en buf C K Site)as Arg.
destruct(Yo8 YaLs(Yhh true)s en setter(w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h & Ptr & Grow & Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(YhcL initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:Yay en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbN _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(YgU s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(Yboj true s en hp buf Ms H Max K YeeE Site a);unfold YA in Cell;unfold YS in Ap2;lia. }
assert(Bounds:forall b len,YtV owns buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(YdSV en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart
Bounds BufAl YeeE T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away2 & _ & Words).
assert(Glob:FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true)).
{ exact(Yao _ _(proj1 storage_allocation_keeps_index)(Yhh true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top;split;[change(Yo(Yl t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
exists(Ydt r arrays);split;[rewrite Glob;exact Name|split;[exact Width|split;[|exact Away2]]].
change(Yay(Yl t)top(Ydt r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(Yl t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(Yboj true s en hp buf Ms H Max K YeeE Site x);unfold YA in Cell;unfold YS in Ap2;lia.
Qed.

Lemma Yjvs:YeGb(Yq2 true).
Proof.
intros s t rv At K Live Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & _).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Ms.
rewrite(proj1 Ms)in Look.
assert(EnLive:YaHM h0 buf owns(set_locals ls(dec_clock s)))by exact(Ycpi h0 buf owns s _ eq_refl Live).
destruct(Reader vs b ls rt _ mid val Look Enter Get EnLive)as(MidLive & K1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(PreLive:YaHM h0 buf owns pre)by exact(Ycpi h0 buf owns mid pre eq_refl MidLive).
assert(KB:Ya pre(strlit "kb")buf).
{ unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact K]. }
destruct(YdEm pre last rv Post KB PreLive Tail)as(Fin & K2).
split;[exact(Ycpi h0 buf owns last t Exit Fin)|].
intros b' len a O Cell;rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a).
rewrite(K2 b' len a O Cell);change(memory mid a=memory s a);rewrite(K1 b' len a O Cell);reflexivity.
Qed.

Lemma live_lookup retshape args g e:
YeGb(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq2 true))).
Proof.
intros s t rv At K Live Run.
pose proof(path_mapped _ _ _ _ M Root)as Mst.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(YN _ _(proj1 Mst)_ _ At)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(YAJ _ mid val(YN _ _(proj1 Mst)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:Yl pre=Yl s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
pose proof(Ycpi h0 buf owns s pre Fr Live)as New.
destruct(Yb03 _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit & Body)].
- split;[exact(Ycpi h0 buf owns pre t(eq_trans Exit Hit)New)|].
intros b len a _ _;rewrite(f_equal(fun x=>memory x a)(eq_trans Exit Hit):memory t a=memory pre a);exact(Same a).
- assert(KB:Ya pre(strlit "kb")buf).
{ unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact K]. }
destruct(Yjvs pre last rv Visit KB New Body)as(Fin & Kept).
split;[exact(Ycpi h0 buf owns last t Exit Fin)|].
intros b len a O Cell;rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(Kept b len a O Cell);exact(Same a).
Qed.
End Live.

 
End Qi4.

Module Qazk.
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
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import Qbn Q9b QaA Qaq QaW QfV Qai Qfh QZ QgL Qgu QN.
Import QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ.
Import Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk.
Import Qfz QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae.
Import Qao QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI.
Import Qda Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan.
Import Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ.
Import Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI.
Import Qf6 Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc.
Import Qha Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9.
Import Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv.
Import Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck.
Import Qhi Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB.
Import Qeb Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qb5.
Import Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA Qdw.
Import QfN QfW Qcs Qcp Qjk QgJ QcP Qbf QaG Q9o QeE Qcd.
Import Qjc QaDK QaKz Qamo QasJ QXN Qip QfO QaC2 Qsz QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT Qei QdF Qh3 Qmy.
Import QhQ QbD QaL Qlf QbK Qs1 QaC Qcv QaP QbL QaF.
Import QgV Qfw Qc7 Qbd QaJ Qbl QkH Qg0 Qg7 QlQ.
Import QlR QiA QfJ QcD Qc9 Qds Qlh Qi5 Qf4 QiE QhT Qfu.
Import QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW.
Import QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja.
Import QlD Qmi Qk3 Qjd QkU QiL Qh6 QXM QXj Qli QI7 Q3S.
Import QkA QaQY QkP.
Import Qlm QaX QhD QaQl QaRJ Qgt QaRA Qaym QLU QwO QbM.
Import QjS Qe0 Qk2 QaOB QaJK Qc2 QfZ Qpi Qbc QbN Q5e QcE.
Import Qf2 QaY Q3T QmM Qd3 QrJ Q94 Qkr Qqq QfB Qbs Q23.
Import Qe4 Q3n Qdr Qbw QapV Qazj QM0 QaHT Qew Q21 QaDm.
Import Qvd QaQ1 Qch QzP QaJI QDf QaJJ QaII QaNS QKs Qs5 QKy.
Import QaHV QaCc Qoi QV0 QeS QmZ QhP QbP Qhp Qll Qio.
Import Qjs Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 QeK QdQ Qhj Ql6 Qkk QnR Qmg Qfx Qdz Qm0.
Import Qap QoA Qo1 QfI QcJ Qnm Qlt Qjl Qa7 Qfe Qoo.
Import Qog Qna QoO QoN QpC QoP QoV Qoe QoR QiQ Qpm.
Import Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1 QnI Qpe Qoh Qlu.
Import QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt Qm2 Qjr QbY.
Import Qjv Ql9 QkR Qk0 QiB Qf9 Qrv QbU Qpw Qn3 Qp3 QMi.
Import Qlb QpR QfC QxU QBB QCl QBU QlA Qg1 QRB Qiz QaH.
Import QiG QIJ QnG QNn QSp QSB QwR QQq QrA QDS Qti QO7.
Import QRU QRf QPj QS5 Qr1 QSS QiZ QJW Q51 QsL.
Import Qauh Q75 Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu.
Import QpH QaDd Qfb QaKt QfX QA2 QaPK Qfo QagD QLZ QtH Qag8.
Import Q0O Qaad QUh QafY Qgn QFe Qo2 Q66 Qapl QmG QabT.
Import QWF Qaqh Qzl QfT QpO Qpn QkX Qtc QlY Qtl Qf0.
Import Qir Qx0 Qdy Q34 Q4Y QGp Q4r QjW Q0c Q5b.
Import Qaat Qjb QbW Qcb Qi4 QuL Qme Qfi Qb6 QmE Qdl.
Import Qik Qk9 Qgk QkN Qid QlN QsR QuM QnO QwW QMs QHY.
Import QsO QPv QOV QPI QPJ QxJ QJ0 Qr4 QNv QPp Qvx.
Import QP0 Qra QPK QQz QkQ QHy QQo Qgr QNQ QHa QIC.
Import QQW QQF QQp QQb QwH QAb Qjo QFL QTo QTp QAu QQ7.
Import QTG QT1 QTT QnD QBo QUQ QTH QUH QabY QOY.
Import QVn QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import Qex QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 Q8k Q3Z.
Import QaPM QaPN QaPO QVm Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK.
Import QaQm QgF QcL QjZ Qjm Qas7 Qiq QQh Ql7 QA4 QFT QagF.
Import Qaw1 Qqh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation get_body:=(Yh guestFn_get_pre_tx_storage).




 



Definition YaYK(owns:word 64->N->Prop)buf ix(b:word 64)n:=YtV owns buf b n \/YV ix b n.

Example storage_index_global_closed:
forallb(Qah.entry_ok(Yae true)YgW)(functions guestAst)=true /\
keeps_key(Yae true)YgW get_body=true.
Proof. vm_compute;split;reflexivity. Qed.

 
End Qazk.

Module QanY.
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

Import SourceSemantics.
Import Base.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi.
Import Qbc QbN Q5e QcE Qf2 QaY Q3T QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QrJ QfB QDS QrA QakP QTJ QTU.
Import QT4 QUC Qals Qar Qcd QlE QrC Q4D QF6 QXu Qjo QkQ.
Import QeE Qs5 Qe0 Qh6 Qa4 Qbd Qea Qmx QFL QgP Qja QaI.
Import Qc9 Qds QQ QQq Qti QwR QakA Q23 Qala QaiQ QbI Qco.
Import QfL Qe2 Qdk Qo0 QkA QfJ QBA QcD QakQ QajT QbT QJ.
Import Qaf QbJ QG Qac Qg0 QiA Qzl QYj Qim.
Import Qat Qfe QgM QUh QFe QWF QXE QakB QNM Qmy.
Import QhU QdK QaS Qoi Q6e Qay QaH QuL Qme Qfi.
Import Qb6 QmE Qgn QgV QaC QmG Qa7 Qap Qdl Qik Qk9 Qgk.
Import QkN Qid QlN QsR QuM Qd0 QnO QwW QHY QLC Qa0 Qex.
Import Q7t QajA QwH Qki Q2i QagC Q2w Qjd Qk3 Q0N Qak1.
Import QxH Qdx QnG Qfu Qah6 QZa Qvx Q1D QHa Q1g QiL Q27.
Import QIC Q2V Q4p Q4q Q5B QJ1 Q1h QlD QYM QYB.
Import Qaas Qmi QkU Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5.
Import QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz.
Import Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF.
Import QMs QsO QmM QPv QOV QPI Qtc QPJ QxJ QJ0 Qf4.
Import QeQ QNv QPp QP0 Qra QPK QQz QaG QQo Qgr QaA.
Import Qa9 QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml.
Import QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp Qli.
Import Qaoc Qani Qaec QGK QKv Qad1 QabT QOt.
Import QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QnD.
Import QBo QUQ Qbf Q7F QamJ QaaM QaO Qag Qcv QaP QbL.
Import Qfw QdF Qc7 Qbl QcG QkH Qai QbG Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR Qlh Qh3 Qi5 Qda QiE QhT QlS.
Import Qlx QlU Qhg QjT Qls QlW QlX Qlw Qdp.
Import QmB Qnd Qud Qbs Qlm QtH Qq8 Qgt Q7T QnP Q5m.
Import Qapy QaqI QI7 QzT Qkr QiG Qqq QIJ QNn QSp QSB QO7.
Import Qde Qe4 QarI QaW QcN QPj QRU QRf QS5 QUT Qao6.
Import QOX QNq Qmo QfI Qfo Qei Qax QagD Qao Qch QDf QLZ.
Import QaZ QbB QarK Qasg Qab Qr1 QXW Qew QxM.
Import QbU Qbw ProtectedGlobal Qd3 Q94 Qam QcQ QadL Qag8 Q0O.
Import Qaad QafY Qo2 Qapl Q75 Qaqh QbD QpL QqR Qa8 Ql8.
Import Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ QBH QbF Qft.
Import Qkp QnN QnS Qac1 QiW QhO Qalt QdS Qakc Qagu QXM QXj.
Import Q3S QaQY QdR QaT.
Import QkP Qaw Qbb QhD QaQl QaRJ QeB QaRA Qeb Qaym.
Import QLU Qbm Qbx QwO QbM Qbn QjS Qk2 Qfv QaOB QaJK Q3n.
Import Qdr QapV Qazj QM0 QaHT Q21 QaDm Qvd Qbi QaQ1 QzP.
Import QaJI QaJJ QaII QaNS QKs Q9o QaC2 QasJ QKy QaHV QaDK Qsz.
Import QaCc Qjc QV0 QeS QmZ QhP QbP Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2.
Import QeK QdQ Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qnm Qlt Qjl Qoo Qog Qna QoO QoN QpC QoP QoV.
Import Qoe QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR.
Import Qk0 QiB QaN QcA Qcu Qf9 QfE Qrv Qpw Qn3 Qp3 QMi.
Import QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv QxU QBB QCl.
Import QBU QlA Qct Qb0 Qg1 QRB Qiz QSS QiZ QJW Q51 QsL.
Import Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK QdV QfT QcT QpO Qpn QkX.
Import QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev Qd4.
Import QcF Q34 Q4Y QGp Q4r QjW Q0c Q5b Qaat Qjb QbW.
Import Qcb Qi4 Q9b QfV Qfh QgL Qgu Qby Qba Qbk Qfz Qfj.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz Qef QdD Qdo.
Import Qc8 Qfl Qez Qe8 QfH QfK Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe.
Import Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qg3 Qf5 QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qaz Qfd Qe3.
Import Qb4 Qfy QaD QcV Qhy Qb5 QbX QfS Qcq Qii Qjx Qdw.
Import QfN QfW Qcs Qjk QgJ QcP QaKz Qamo QXN Qip QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT QhQ QbK Qs1.
Import QabY QOY QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 QaPM QaPN.
Import QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm QgF QcL.
Import QjZ Qas7 Qiq QQh Ql7 QA4 QFT QagF Qaw1 Qqh Qazk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.




 






Lemma Yanz {F}(s z:state 64 F)heap heap' ix:
Yay s heap ix ->w2n heap<=w2n heap' ->memaddrs z=memaddrs s ->be z=be s ->
(forall b n a,YV ix b n ->YA b n a ->memory z a=memory s a) ->Yay z heap' ix.
Proof.
intros(L & Wd & Wide & C)Grow Dom Be Same;split;[exact L|split;[exact Wd|split;[exact Wide|]]].
exact(Yfr s z heap heap' _ _ _(table_lanes ix)_ C Grow Wd eq_refl Dom Be Same).
Qed.

 



 
End QanY.

Module QajU.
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
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import Qbn Q9b QaA Qaq QaW QfV Qai Qfh QZ QgL Qgu QN.
Import QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ.
Import Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk.
Import Qfz QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae.
Import Qao QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI.
Import Qda Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan.
Import Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ.
Import Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI.
Import Qf6 Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc.
Import Qha Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9.
Import Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv.
Import Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck.
Import Qhi Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB.
Import Qeb Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qb5.
Import Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA Qdw.
Import QfN QfW Qcs Qcp Qjk QgJ QcP Qbf QaG Q9o QeE Qcd.
Import Qjc QaDK QaKz Qamo QasJ QXN Qip QfO QaC2 Qsz QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT Qei QdF Qh3 Qmy.
Import QhQ QbD QaL Qlf QbK Qs1 QaC Qcv QaP QbL QaF.
Import QgV Qfw Qc7 Qbd QaJ Qbl QkH Qg0 Qg7 QlQ.
Import QlR QiA QfJ QcD Qc9 Qds Qlh Qi5 Qf4 QiE QhT Qfu.
Import QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW.
Import QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja.
Import QlD Qmi Qk3 Qjd QkU QiL Qh6 QXM QXj Qli QI7 Q3S.
Import QkA QaQY QkP.
Import Qlm QaX QhD QaQl QaRJ Qgt QaRA Qaym QLU QwO QbM.
Import QjS Qe0 Qk2 QaOB QaJK Qc2 QfZ Qpi Qbc QbN Q5e QcE.
Import Qf2 QaY Q3T QmM Qd3 QrJ Q94 Qkr Qqq QfB Qbs Q23.
Import Qe4 Q3n Qdr Qbw QapV Qazj QM0 QaHT Qew Q21 QaDm.
Import Qvd QaQ1 Qch QzP QaJI QDf QaJJ QaII QaNS QKs Qs5 QKy.
Import QaHV QaCc Qoi QV0 QeS QmZ QhP QbP Qhp Qll Qio.
Import Qjs Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 QeK QdQ Qhj Ql6 Qkk QnR Qmg Qfx Qdz Qm0.
Import Qap QoA Qo1 QfI QcJ Qnm Qlt Qjl Qa7 Qfe Qoo.
Import Qog Qna QoO QoN QpC QoP QoV Qoe QoR QiQ Qpm.
Import Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1 QnI Qpe Qoh Qlu.
Import QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt Qm2 Qjr QbY.
Import Qjv Ql9 QkR Qk0 QiB Qf9 Qrv QbU Qpw Qn3 Qp3 QMi.
Import Qlb QpR QfC QxU QBB QCl QBU QlA Qg1 QRB Qiz QaH.
Import QiG QIJ QnG QNn QSp QSB QwR QQq QrA QDS Qti QO7.
Import QRU QRf QPj QS5 Qr1 QSS QiZ QJW Q51 QsL.
Import Qauh Q75 Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu.
Import QpH QaDd Qfb QaKt QfX QA2 QaPK Qfo QagD QLZ QtH Qag8.
Import Q0O Qaad QUh QafY Qgn QFe Qo2 Q66 Qapl QmG QabT.
Import QWF Qaqh Qzl QfT QpO Qpn QkX Qtc QlY Qtl Qf0.
Import Qir Qx0 Qdy Q34 Q4Y QGp Q4r QjW Q0c Q5b.
Import Qaat Qjb QbW Qcb Qi4 QuL Qme Qfi Qb6 QmE Qdl.
Import Qik Qk9 Qgk QkN Qid QlN QsR QuM QnO QwW QMs QHY.
Import QsO QPv QOV QPI QPJ QxJ QJ0 Qr4 QNv QPp Qvx.
Import QP0 Qra QPK QQz QkQ QHy QQo Qgr QNQ QHa QIC.
Import QQW QQF QQp QQb QwH QAb Qjo QFL QTo QTp QAu QQ7.
Import QTG QT1 QTT QnD QBo QUQ QTH QUH QabY QOY.
Import QVn QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import Qex QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 Q8k Q3Z.
Import QaPM QaPN QaPO QVm Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK.
Import QaQm QgF QcL QjZ Qjm Qas7 Qiq QQh Ql7 QA4 QFT QagF.
Import Qaw1 Qqh Qazk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation get_body:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).

Lemma ready_frame {F}(s t:state 64 F)hp ix:Yl t=Yl s ->Yay s hp ix ->Yay t hp ix.
Proof.
intros Fr(L & W & Wide & C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes ix)_ C(N.le_refl _)W eq_refl).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Fr;reflexivity.
- change(be(Yl t)=be(Yl s));rewrite Fr;reflexivity.
- intros b n cell _ _;change(memory(Yl t)cell=memory(Yl s)cell);rewrite Fr;reflexivity.
Qed.

 
Lemma YQV {F}(s:state 64 F)hp ix:
Yay s hp ix ->forall b n,YV ix b n ->w2n(Yv ix)<=w2n b.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & Shape)b n Seg.
assert(L:exists pos,YdP s(Yv ix)(array_keys(table_arrays_at ix))(array_nodes(table_arrays_at ix))
(array_order(table_arrays_at ix))pos(Yas ix)(Qar.table_stride ix)(YcT(table_arrays_at ix))).
{ destruct Shape as[(L & _ & _)|(pos & next & ((L & _) & _) & _)];[exists(n2w 0)|exists pos];exact L. }
destruct L as(pos & (TR & NR & OR) & K & KR & _).
unfold YV,YJE,Ytq in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Section Fixed.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out:word 64)(r ix:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YS b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,YD7 bs r b n ->YS b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n Yy.
Hypothesis Width:Yas ix=60.
Hypothesis Sep:Yat(YtV owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en get_body getter ->
YbsD hp bs bo out r getter ->Ya getter(strlit "addr")addr ->
FLOOKUP(globals getter)(Yae true)=Some(ValWord(Yv ix)) ->Yay getter hp ix ->
evaluate(get_body,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
YaHM h0 buf owns mid /\Yb0 owns getter mid.
























End Fixed.

 
End QajU.

Module QaQ3.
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
Import Parameters.
Import QcX QaMP Qbjp QbhC Qmd Qaw Qae Qad Qar Qa4 Qaq QaI QY Qah QQ QN QT Qbx QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YlO5 {F}(s:state 64 F)hp ws item:
YbR s hp ws item ->eval s Ychn=Some(ValWord(Yv item)).
Proof.
intros(Name & (Domain & WordAt) & _).
unfold Ychn;cbn[eval extra.OPT_MMAP];rewrite Name.
change(mem_load One(ws+n2w 32)%w(memaddrs s)(memory s)(structs s)=
Some(ValWord(Yv item))).
cbn[mem_load mem_load_f];destruct(classical_dec _)as[Read|Not];[exact(f_equal(fun x=>Some(Val x))WordAt)|contradiction].
Qed.

Theorem YcNJ {F}(s t:state 64 F)hp fp sp ws item ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
sourceBase<=w2n ws ->YbR s hp ws item ->
evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\
YbR t stop ws item.
Proof.
intros M A O WsLow(Binding & (Domain & WordAt) & Size & Older & Ready)Run.
destruct(YaYr s t hp fp sp ret M A O Run)as(stop & Ptr & Grow & Max).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
assert(Frame:forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low Fit;apply(Ycwy s t hp fp sp ret a M A O Run Fit).
intro Bad;rewrite Bad in Low;change(88<=24)in Low;lia. }
destruct decoder_keeps_ws as(C & Safe).
exists stop;split;[exact Ptr|split;[exact(conj Grow Max)|]].
split;[rewrite(Yao _ _ C(Yh guestFn_decode_witness_to_mpt,s)(proj1 M)Safe _ _ Run);exact Binding|].
split.
- split;[now rewrite Dom|unfold Yj in *;rewrite Frame;[exact WordAt| |]].
+ rewrite Yq by(pose proof(w2n_lt(Yv item));lia).
unfold sourceBase in WsLow;lia.
+ assert(Header:YV item(Yv item)88)by(left;auto).
pose proof(proj2(Yc1 s hp item _ _ Ready Header))as Room.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yfr s t hp stop _ _ _(table_lanes item)_
Contents Grow Width eq_refl Dom Endian _).
intros b len a Region Cell.
pose proof(YgU s hp _ _ _ _ Contents Base Wide b len Region)as(Low & _ & Fit).
unfold YA in Cell;apply Frame;lia.
Qed.
End QaQ3.

Module QaUv.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QcX QaQ3 Qanc QaMP Qamo QXN Qch QbB Qh3 Qao QagD Qei Qax Qaf Qac QN QT QJ QU Qar Qad Qcb.













Definition Yc81 {F}(s:state 64 F)ws tab regions :=
exists hp item,Yo s hp /\Yv item=tab /\
YbR s hp ws item /\Yat regions item.

Theorem YkrX {F}(suffix:state 64 F)regions:
code suffix=Yi ->
(forall cache,reached Yck suffix Yvb cache ->
exists ws tab,Yc81 cache ws tab regions /\
forall en,reached Yvb cache(Yh guestFn_htab_set)en ->
Yc81 en ws tab regions) ->
YDG suffix regions.
Proof.
intros Code Owned cache en tab Origin Read At T.
destruct(Yhbs suffix en Code At)as(entry & Entry & Path).
pose proof(YN _ _ Code _ _ Entry)as CodeEntry.
destruct(Owned entry Entry)as(ws & target & Current & AtSetter).
destruct(Yg2u entry en CodeEntry Path)as(ptr & key & value & Pointer & Arg & _).
destruct(Current)as(h & q & H & Address & Cache & Split).
pose proof(YlO5 entry h ws q Cache)as ByRecord.
rewrite Address,Pointer in ByRecord;injection ByRecord as <-.
unfold Ya in T,Arg;rewrite T in Arg;injection Arg as <-.
destruct(AtSetter en Path)as(hp & item & Ptr & Name & Prev & Apart).
exists hp,item;split;[exact Ptr|split;[exact Name|split;[|exact Apart]]].
apply(YaO en hp item).
exact(proj2(proj2(proj2(proj2 Prev)))).
Qed.
End QaUv.

Module Qcr2.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qbu QN QJ Qaf Qax Qbi Qac Qei Qfo.

Section Prefix.
Context(mark:prog 64->bool) (closed:funname->bool).

Definition Yehm(p:prog 64) :=
match p with
| Call None f _|Call(Some(_,None))f _=>closed f
| Seq head tail=>excludes_site mark closed head && excludes_site mark closed tail
| _=>false end.

Fixpoint checked_marked_prefix p :=
if mark p then Yehm p else
match p with
| Dec _ _ _ q=>checked_marked_prefix q
| Seq head tail=>excludes_site mark closed head && checked_marked_prefix tail
| DecCall _ _ f _ q=>closed f && checked_marked_prefix q
| _=>false end.

Hypothesis Table:forallb(YaE mark closed)(functions guestAst)=true.

Local Lemma YcPM {F} p(s:state 64 F)q u:
code s=Yi ->excludes_site mark closed p=true ->reached p s q u ->mark q=true ->False.
Proof. intros C E At Mark;pose proof(YaT _ _ Table _ _ _ _ C E At);congruence. Qed.

Local Lemma YjC6 {F} p(s:state 64 F)q u:
code s=Yi ->Yehm p=true ->reached p s q u ->mark q=true ->
caller_path mark q u p s.
Proof.
intros C E At Mark;destruct(Ya5 _ _ _ _ At)as[(-> & ->)|(v & st & Step & Rest)];[now constructor|].
exfalso;destruct Step;cbn[Yehm]in E;try discriminate E.
- apply Bool.andb_true_iff in E as[Head _].
exact(YcPM _ _ _ _ C Head Rest Mark).
- apply Bool.andb_true_iff in E as[_ Tail].
eapply YcPM;[|exact Tail|exact Rest|exact Mark].
rewrite(evaluate_code_invariant _ _ _ _ H);exact C.
- assert(Allowed:closed f=true).
{ destruct kind as[[dst hh]|];[destruct hh|];try discriminate E;exact E. }
exact(YcPM body(set_locals ls(dec_clock s))_ _ C
(Yeh _ _ Table _ _ _ _ _ _ C H Allowed)Rest Mark).
Qed.

Theorem Yehl {F} p(s:state 64 F)q u:
checked_marked_prefix p=true ->code s=Yi ->reached p s q u ->mark q=true ->
caller_path mark q u p s.
Proof.
revert s;induction p;intros start Check Code At Mark;
cbn[checked_marked_prefix]in Check;destruct(mark _)eqn:Here in Check;
try solve[exact(YjC6 _ _ _ _ Code Check At Mark)];try discriminate Check.
all:destruct(Ya5 _ _ _ _ At)as[(Eq & Id)|(v & st & Edge & Rest)];
[rewrite <-Eq in Mark;congruence|].
- inversion Edge;subst.
eapply after_dec;[exact Here|eassumption|reflexivity|exact(IHp(set_var m val start)Check Code Rest Mark)].
- apply Bool.andb_true_iff in Check as[Head Tail].
inversion Edge;subst.
+ exfalso;eapply YcPM;eassumption.
+ eapply after_seq;try eassumption.
apply IHp2;[exact Tail| |exact Rest|exact Mark].
lazymatch goal with Run:evaluate(_,_)= (None,_)|-_ =>
rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code
end.
- apply Bool.andb_true_iff in Check as[Allowed Tail].
inversion Edge;subst.
+ exfalso;eapply YcPM;[| |exact Rest|exact Mark];[exact Code|].
eapply Yeh;[exact Table|exact Code|eassumption|exact Allowed].
+ eapply after_bind;try eassumption;try reflexivity.
apply IHp;[exact Tail| |exact Rest|exact Mark].
lazymatch goal with Run:evaluate(_,_)=(Some(panSem.Return _),?fin)|-_ =>
change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact Code
end.
Qed.
End Prefix.

Section Frame.
Context {F:Type}(mark:prog 64->bool)(allow:funname->bool)
(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).

Hypothesis Code:code start=Yi.
Hypothesis Calls:YwI root start P allow.

Theorem YhZu target u p s:
caller_path mark target u p s ->
checked_frame_control(fun _=>false)allow(before_mark mark p)=true ->
reached root start p s ->P(Yl s) ->P(Yl u).
Proof.
intros Path;induction Path as[On|k sh e q st v Off E Val Path IH|
a q st mid Off Run Path IH|k sh f args q st body ls rt v mid Off Entry Run Val Ret Path IH].
- intros _ _ Initial;exact Initial.
- cbn[before_mark];rewrite Off;intros Check At Initial.
apply IH;[exact Check|eapply reached_child;[exact At|apply dec_run;assumption]|exact Initial].
- cbn[before_mark];rewrite Off;cbn[checked_frame_control];intros Check At Initial.
apply Bool.andb_true_iff in Check as[Head Tail].
apply IH;[exact Tail|eapply reached_child;[exact At|apply seq_right_run;exact Run]|].
exact(YKw root start P Code(fun _=>false)allow Calls
ltac:(intros;discriminate)a Head st mid None
(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Run Logic.I Initial).
- cbn[before_mark];rewrite Off;cbn[checked_frame_control];intros Check At Initial.
apply Bool.andb_true_iff in Check as[Allowed Tail].
apply IH;[exact Tail|eapply reached_child;[exact At|eapply continuation_run;eassumption]|].
assert(Entered:reached root start body(set_locals ls(dec_clock st))).
{ eapply reached_child;[exact At|eapply bound_run;exact Entry]. }
destruct Entry as(vs & _ & Lookup & _);rewrite(YN _ _ Code _ _ At)in Lookup.
exact(Calls f vs body ls rt Allowed Lookup _ _ v Entered Run Initial).
Qed.
End Frame.
End Qcr2.

Module QaWN.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaUv Qanc QaMP Qcr2 Qbu QaM Qb2C Qax Qch QbB Qh3 Qao Qac Qei Qaf Qbi QJ QN QT QaU.

Definition Yde6 f :=
(bool_decide(f=strlit "htab_get") || bool_decide(f=strlit "decode_witness_to_mpt"))%bool.

Local Definition Ychk :=
match YcKr with DecCall _ _ _ _(Seq _(DecCall _ _ _ _ tail))=>tail|_=>Skip end.
Local Definition YcKo :=
match Ychk with Seq head _=>head|_=>Skip end.
Local Definition YfyP :=
match Ychk with Seq _ tail=>tail|_=>Skip end.
Local Definition Yboz(p:prog 64):=
match p with
| Seq(Call _ f[Var Local tab;Var Local key;_])(panLang.Return(Var Local arg))=>
bool_decide(f=strlit "htab_set" /\tab=strlit "t" /\key=strlit "root" /\arg=strlit "node")
| _=>false end.

Local Example cache_publication_sites :
YeS Yboz Yvb=[Ychk;Ychk].
Proof. vm_compute;reflexivity. Qed.

Local Example cache_publication_prefix_checked :
forallb(YaE Yboz Yaz4)(functions guestAst)=true /\
checked_marked_prefix Yboz Yaz4 Yvb=true /\
excludes_before_gate Yboz YboC Yaz4 Yvb=true /\
checked_frame_control(fun _=>false)Yde6
(before_mark Yboz Yvb)=true /\
checked_marked_prefix YboC Yaz4 YcKo=true /\
excludes_site YboC Yaz4 YfyP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YlO3 {F}(cache en:state 64 F)P:
code cache=Yi ->
YwI Yvb cache P Yde6 ->
P(Yl cache) ->
reached Yvb cache(Yh guestFn_htab_set)en ->
P(Yl en).
Proof.
intros Code Calls Initial At.
destruct setter_incoming_checked as(Decl & Parents).
destruct(Ygb YF5(fun _=>false)YJk Decl Parents
Yvb cache en(Yh guestFn_htab_set)Code eq_refl eq_refl At eq_refl)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate|].
assert(Write:YboC site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];exact Name. }
destruct cache_publication_prefix_checked as(Closed & PathCheck & Gate & CutCheck & CallCheck & RetCheck).
destruct(YeWo Yboz YboC Yaz4
(proj1 cache_operands_checked)Yvb cache site caller Code Gate Site Write)
as(p & gate & Marker & Visit & Local).
pose proof(Yehl Yboz Yaz4 Closed
Yvb cache p gate PathCheck Code Visit Marker)as Path.
pose proof(YhZu Yboz Yde6
Yvb cache P Code Calls _ _ _ _ Path CutCheck(reached_root _ _)Initial)as Kept.
pose proof(Yc9 Yboz Yvb cache gate p Code Visit Marker)as Known.
rewrite cache_publication_sites in Known.
assert(Target:p=Ychk)by(destruct Known as[<-|[<-|[]]];reflexivity).
subst p.
change(reached(Seq YcKo YfyP)gate site caller)in Local.
destruct(Ya5 _ _ _ _ Local)as[(Eq & Id)|(q & st & Step & Rest)];[rewrite <-Eq in Write;discriminate Write|].
pose proof(YN _ _ Code _ _ Visit)as GateCode.
inversion Step;subst.
- lazymatch type of Rest with reached _ ?st _ _ =>
pose proof(Yehl YboC Yaz4(proj1 cache_operands_checked)
YcKo st site caller CallCheck GateCode Rest Write)as Stop end.
unfold YcKo,Ychk,YcKr,Yvb in Stop.
cbn[Yh guestFn_ws_storage_trie body]in Stop.
inversion Stop;subst;exact Kept.
- lazymatch goal with Run:evaluate(YcKo,_)=(None,?st)|-_ =>
pose proof(YaT _ _(proj1 cache_operands_checked)_ st _ _
(eq_trans(evaluate_code_invariant _ _ _ _ Run)GateCode)RetCheck Rest)as No end.
congruence.
Qed.
End QaWN.

Module QaMS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcX Qar Qbx Qdp Qaq QbT Qah QaMP Qad Qae QU QZ QaI QY QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Ya1q ws(owns:word 64->N->Prop)b len :=
(b=ws /\len=40) \/owns b len.

Example cache_setter_retains_ws :
forallb(Qah.entry_ok(strlit "ws")Yaz4)(functions guestAst)=true /\
keeps_key(strlit "ws")Yaz4(Yh guestFn_htab_set)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yfjy {F}(s t:state 64 F)hp ws item owns key value ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
sourceBase<=w2n ws ->YbR s hp ws item ->Yat owns item ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Yb5 32(Ya1q ws owns)key ->
Ya s(strlit "t")(Yv item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop arrays,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
YbR t stop ws(Ydt item arrays) /\Yat owns(Ydt item arrays) /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low(Ws & (Domain & Pointer) & Width & Older & Ready)Away Bounds(Fit & Cover)T K V Run.
set(regions:=Ya1q ws owns).
assert(Header:YV item(Yv item)88)by(left;auto).
pose proof(proj2(Yc1 s hp item _ _ Ready Header))as Room.
assert(Apart:Yat regions item).
{ intros b len c n[(-> & ->)|Own]Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(Yc1 s hp item _ _ Ready Seg));lia. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|Own];[unfold sourceBase in Low;lia|exact(Bounds b len Own)]. }
assert(Group:YdC s hp regions[item]).
{ split;[intros r[<-|[]];exact(conj Ready Apart)|intros p q[<-|[]] [<-|[]];congruence]. }
assert(Query:forall a,Yct key(Yas item)a ->
exists b len,Ymx regions[]b len /\YA b len a).
{ intros a Kind;rewrite Width in Kind;destruct(Cover a Kind)as(b & len & R & Cell).
exists b,len;exact(conj(or_introl R)Cell). }
destruct(Ybga s t hp regions item[]key value ret Group
(fun _ In=>ltac:(contradiction))RegionBounds Query ltac:(now rewrite Width)
H A Limit M T K V Run)as(stop & arrays & Ptr & Align & Span & Final & Keep).
destruct(proj1 Final(Ydt item arrays)(or_introl eq_refl))as(New & SeparatedRanges).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & _).
exists stop,arrays;split;[exact Ptr|split;[exact Align|split;[exact Span|]]].
split.
- split.
+ rewrite(Yao _ _(proj1 cache_setter_retains_ws) (Yh guestFn_htab_set,s)
(proj1 M)(proj2 cache_setter_retains_ws)_ _ Run);exact Ws.
+ split;[split;[now rewrite Dom|]|exact(conj Width(conj Older New))].
unfold Yj in *;rewrite(Keep ws 40 _(or_introl(or_introl(conj eq_refl eq_refl)))).
* exact Pointer.
* unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b len c n O St;exact(SeparatedRanges b len c n(or_intror O)St)|].
intros b len a O Cell;exact(Keep b len a(or_introl(or_intror O))Cell).
Qed.
End QaMS.

Module Qb2F.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QaUv QaWN QcX QaQ3 QaMS Qanc QaMP Qdp Qaq QU Qar QdF QXN Qei QQ QN QJ Qab Qad Qaw Qac QT Qs5 Qaf Qaa Qamo QasJ Qe0 Qa4 Qc9 QaG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QcL Qai QaW QG.
Theorem YhS0 {F}(cache:state 64 F)ws tab regions:
mapped cache ->sourceBase<=w2n ws ->
(forall en,reached Yvb cache(Yh guestFn_decode_witness_to_mpt)en ->Y7 en) ->
YwI Yvb cache
(fun s=>Yc81 s ws tab regions)Yde6.
Proof.
intros M Low Arenas f vs p ls rt Call Lookup en fin rv At Run Keep.
unfold Yde6 in Call;apply Bool.orb_true_iff in Call as[Eq|Eq];
apply bool_decide_spec in Eq;subst f.
- lookup_merge_table_body Lookup(Yh guestFn_htab_get).
rewrite(YAJ en fin rv(YN _ _(proj1 M)_ _ At)Run);exact Keep.
- lookup_merge_table_body Lookup(Yh guestFn_decode_witness_to_mpt).
destruct Keep as(hp & item & H & Address & Own & Apart).
destruct(Arenas _ At)as(h & fp & sp & P & O).
change(Yo en hp)in H;unfold Yo in H;rewrite(proj1 P)in H;injection H as <-.
destruct(YcNJ en fin h fp sp ws item rv(path_mapped _ _ _ _ M At)
P O Low Own Run)as(stop & Ptr & Grow & Cache).
exists stop,item;exact(conj Ptr(conj Address(conj Cache Apart))).
Qed.

Theorem YcUd {F}(start suffix:state 64 F)regions lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yck suffix ->lower<=clock(snd(evaluate(Yck,suffix))) ->
mapped suffix ->
(forall cache,reached Yck suffix Yvb cache ->
exists ws tab,sourceBase<=w2n ws /\Yc81 cache ws tab regions) ->
YDG suffix regions.
Proof.
intros Map Base U P Seen Time M Layout;apply(YkrX suffix regions(proj1 M)).
intros cache At;destruct(Layout cache At)as(ws & tab & Low & Ready).
pose proof(path_mapped _ _ _ _ M At)as Mc.
exists ws,tab;split;[exact Ready|].
intros en Path;apply(YlO3 cache en
(fun s=>Yc81 s ws tab regions)(proj1 Mc));[|exact Ready|exact Path].
apply(YhS0 cache ws tab regions Mc Low).
intros u Site;pose proof(Yn _ _ _ _ _ _ At Site)as Inner.
apply(YlZ start u(Yh guestFn_decode_witness_to_mpt)lower Map Base U P eq_refl(Yn _ _ _ _ _ _ Seen Inner)).
pose proof(YaN _ _ _ _ Inner)as Bound;pose proof(evaluate_clock(Yh guestFn_decode_witness_to_mpt)u)as ClockBound.
destruct(evaluate(Yh guestFn_decode_witness_to_mpt,u))as[res fin]eqn:R;specialize(ClockBound res fin eq_refl);exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ Bound ClockBound)).
Qed.
End Qb2F.

Module QaAi.
Import Qb2F.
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
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qbn Q9b QaA Qaq QaW QfV Qai Qfh QZ QgL Qgu QN.
Import QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ.
Import Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk.
Import Qfz QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae.
Import Qao QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI.
Import Qda Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan.
Import Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ.
Import Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI.
Import Qf6 Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc.
Import Qha Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9.
Import Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv.
Import Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck.
Import Qhi Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB.
Import Qeb Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qb5.
Import Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA Qdw.
Import QfN QfW Qcs Qcp Qjk QgJ QcP Qbf QaG Q9o QeE Qcd.
Import Qjc QaDK QaKz Qamo QasJ QXN Qip QfO QaC2 Qsz QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT Qei QdF Qh3 Qmy.
Import QhQ QbD QaL Qlf QbK Qs1 QaC Qcv QaP QbL QaF.
Import QgV Qfw Qc7 Qbd QaJ Qbl QkH Qg0 Qg7 QlQ.
Import QlR QiA QfJ QcD Qc9 Qds Qlh Qi5 Qf4 QiE QhT Qfu.
Import QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW.
Import QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja.
Import QlD Qmi Qk3 Qjd QkU QiL Qh6 QXM QXj Qli QI7 Q3S.
Import QkA QaQY QkP.
Import Qlm QaX QhD QaQl QaRJ Qgt QaRA Qaym QLU QwO QbM.
Import QjS Qe0 Qk2 QaOB QaJK Qc2 QfZ Qpi Qbc QbN Q5e QcE.
Import Qf2 QaY Q3T QmM Qd3 QrJ Q94 Qkr Qqq QfB Qbs Q23.
Import Qe4 Q3n Qdr Qbw QapV Qazj QM0 QaHT Qew Q21 QaDm.
Import Qvd QaQ1 Qch QzP QaJI QDf QaJJ QaII QaNS QKs Qs5 QKy.
Import QaHV QaCc Qoi QV0 QeS QmZ QhP QbP Qhp Qll Qio.
Import Qjs Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 QeK QdQ Qhj Ql6 Qkk QnR Qmg Qfx Qdz Qm0.
Import Qap QoA Qo1 QfI QcJ Qnm Qlt Qjl Qa7 Qfe Qoo.
Import Qog Qna QoO QoN QpC QoP QoV Qoe QoR QiQ Qpm.
Import Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1 QnI Qpe Qoh Qlu.
Import QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt Qm2 Qjr QbY.
Import Qjv Ql9 QkR Qk0 QiB Qf9 Qrv QbU Qpw Qn3 Qp3 QMi.
Import Qlb QpR QfC QxU QBB QCl QBU QlA Qg1 QRB Qiz QaH.
Import QiG QIJ QnG QNn QSp QSB QwR QQq QrA QDS Qti QO7.
Import QRU QRf QPj QS5 Qr1 QSS QiZ QJW Q51 QsL.
Import Qauh Q75 Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu.
Import QpH QaDd Qfb QaKt QfX QA2 QaPK Qfo QagD QLZ QtH Qag8.
Import Q0O Qaad QUh QafY Qgn QFe Qo2 Q66 Qapl QmG QabT.
Import QWF Qaqh Qzl QfT QpO Qpn QkX Qtc QlY Qtl Qf0.
Import Qir Qx0 Qdy Q34 Q4Y QGp Q4r QjW Q0c Q5b.
Import Qaat Qjb QbW Qcb Qi4 QuL Qme Qfi Qb6 QmE Qdl.
Import Qik Qk9 Qgk QkN Qid QlN QsR QuM QnO QwW QMs QHY.
Import QsO QPv QOV QPI QPJ QxJ QJ0 Qr4 QNv QPp Qvx.
Import QP0 Qra QPK QQz QkQ QHy QQo Qgr QNQ QHa QIC.
Import QQW QQF QQp QQb QwH QAb Qjo QFL QTo QTp QAu QQ7.
Import QTG QT1 QTT QnD QBo QUQ QTH QUH QabY QOY.
Import QVn QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import Qex QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 Q8k Q3Z.
Import QaPM QaPN QaPO QVm Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK.
Import QaQm QgF QcL QjZ Qjm Qas7 Qiq QQh Ql7 QA4 QFT QagF.
Import Qaw1 Qqh Qazk QajU QaUv QaWN QcX QaQ3 QaMS QaMJ QyO.
Import Qs8 QnT Qoj QJM QJD Qou QvJ QKk QKa Q7Q Qcz QaKc.
Import Qcn QaKw Qbg Qmd Q6N QatJ QtX QN9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation get_body:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).

Local Lemma cache_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YDd;eassumption]]. Qed.

 
Definition YVA(ws:word 64)item(b:word 64)n:=(b=ws /\n=40) \/YV item b n.

Lemma YbSG {F}(s t:state 64 F)hp stop ws item:
YbR s hp ws item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall b n a,YVA ws item b n ->YA b n a ->memory t a=memory s a) ->
YbR t stop ws item.
Proof.
intros(Ws & (D & W) & Size & Older & (L & Wd & Wide & C))Grow Dom Be G Keep.
split;[rewrite G;exact Ws|split;[split|split;[exact Size|split;[exact Older|]]]].
- rewrite Dom;exact D.
- unfold Yj in *;rewrite(Keep ws 40);[exact W|left;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt(Yv item));lia);lia.
- split;[exact L|split;[exact Wd|split;[exact Wide|]]].
exact(Yfr s t hp stop _ _ _(table_lanes item)_ C Grow Wd eq_refl Dom Be(fun b n a Seg Cell=>Keep b n a(or_intror Seg)Cell)).
Qed.
Lemma Yv3 {F}(s t:state 64 F)hp ws item:
Yl t=Yl s ->YbR s hp ws item ->YbR t hp ws item.
Proof.
intros Fr Cache;apply(YbSG s t hp hp ws item Cache(N.le_refl _)).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Fr;reflexivity.
- change(be(Yl t)=be(Yl s));rewrite Fr;reflexivity.
- change(FLOOKUP(globals(Yl t))(strlit "ws")=FLOOKUP(globals(Yl s))(strlit "ws"));rewrite Fr;reflexivity.
- intros b n a _ _;change(memory(Yl t)a=memory(Yl s)a);rewrite Fr;reflexivity.
Qed.

 






Section Cached.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out ws:word 64)(r ix item:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YS b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,YD7 bs r b n ->YS b n buf 64.
Hypothesis CacheBuf:forall b n,YVA ws item b n ->YS b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n Yy.
Hypothesis Width:Yas ix=60.
Hypothesis Sep:Yat(YtV owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en get_body getter ->
YbsD hp bs bo out r getter ->Ya getter(strlit "addr")addr ->
FLOOKUP(globals getter)(Yae true)=Some(ValWord(Yv ix)) ->Yay getter hp ix ->
YbR getter hp ws item ->
evaluate(get_body,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
YaHM h0 buf owns mid /\Yb0 owns getter mid.
























End Cached.

 
End QaAi.

Module QaE0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QpJ QhO Qcg Qag8 QaZ Qaad QbW5 Qazi QmM Qac Qax QN QT Qaf QJ Qaa QG.

Definition YcbR :=
match Yi1 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Yda8 :=
match YcbR with Seq p _=>p|_=>Skip end.
Definition YayL :=
match Yda8 with If _ p _=>p|_=>Skip end.
Definition Ylmd :=
match YcbR with Seq _ q=>q|_=>Skip end.
Definition Yfa2 : exp 64 :=
Cmp NotEqual(RField 0(Var Local(strlit "e"))) (Const(n2w 0)).
Definition YhbX : list(exp 64) :=
[Var Local(strlit "inner");Var Local(strlit "j")].
Definition YbzF(p:prog 64):=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "idx_start_storage")|_=>false end.
Definition YdZD := [binding_tail;seq_first;conditional_yes].

Example storage_item_index_checked :
unique_route YdZD YbzF Yi1 YayL /\
scope_route YdZD YbzF YbG.
Proof. vm_compute;repeat split;reflexivity. Qed.




Lemma Yhb0 :
Yi1=DecCall(strlit "e")(Comb[One;One;One])(strlit "htab_item")
YhbX YcbR.
Proof. reflexivity. Qed.

Lemma Ylmg : YcbR=Seq Yda8 Ylmd.
Proof. reflexivity. Qed.

Lemma Ylme : Yda8=If Yfa2 YayL Skip.
Proof. reflexivity. Qed.

Local Abbreviation item_body:=(Yh guestFn_htab_item).
Local Opaque Yi guestAst.

Theorem Yk3v {F} scope(initial b caller:state 64 F):
scope_route YdZD YbzF scope ->
code initial=Yi ->reached QG.entry_call initial scope b ->
reached scope b YayL caller ->
exists x en finish slot value,
reached scope b Yi1 x /\
(exists ls rt,QJ.entry_call x(strlit "htab_item")YhbX item_body ls rt /\
en=set_locals ls(dec_clock x)) /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);slot;value])),finish) /\
eval caller(RField 1(Var Local(strlit "e")))=Some slot /\
eval caller(RField 2(Var Local(strlit "e")))=Some value /\
Yl caller=Yl x /\
(forall k,k<>strlit "e" ->FLOOKUP(locals caller)k=FLOOKUP(locals x)k).
Proof.
intros Scope Code Root Site.
pose proof(YN _ _ Code _ _ Root)as C.
pose proof(proj1 storage_item_index_checked)as Route.
destruct(Ybxg _ _ _ _ _ _ _ _ Route Scope Code Root Site)
as(x & At & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3 & Id & End).
change(Some YcbR=Some p1)in A1;injection A1 as <-.
change(Some Yda8=Some p2)in A2;injection A2 as <-.
change(Some YayL=Some p3)in A3;injection A3 as <-;subst y3.
rewrite Ylme in B3;inversion B3;subst.
rewrite Ylmg in B2;inversion B2;subst.
rewrite Yhb0 in B1;inversion B1;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;
rewrite(YN _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof H as Call;destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite(YN _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;[injection Look as DeclBody Binds ReturnShape;subst body|discriminate Look]end.
match goal with Exec:evaluate(?p,?entry)=(Some(panSem.Return ?result),?z) |- _=>
pose proof Exec as Evaluated
end.
assert(Cx:code(set_locals ls(dec_clock x))=Yi)by exact(YN _ _ C _ _ At).
pose proof(YIJ item_body eq_refl _ _ _ Cx Evaluated)as Frame.
destruct(YcUT _ _ _ Evaluated)as[Empty|(slot & value & Nonempty)].
+ lazymatch type of Empty with ?result=empty_item=>subst result end.
lazymatch goal with Test:eval _ Yfa2=Some(ValWord ?w) |- _=>
cbn[Yfa2 eval set_var set_locals locals empty_item]in Test;
rewrite FLOOKUP_UPDATE in Test;
change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as <-
end.
lazymatch goal with Branch:(if _ then YayL else Skip)=YayL |- _=>
change(Skip=YayL)in Branch;vm_compute in Branch;discriminate Branch
end.
+ lazymatch type of Nonempty with ?result=_=>subst result end.
exists x,(set_locals ls(dec_clock x)),u,slot,value.
split;[exact At|split;[exists ls;eexists;split;[exact Call|reflexivity]|]].
split;[eassumption|split;[|split]].
* cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* split;[exact Frame|].
intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence.
Qed.
End QaE0.

Module Qaqr.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaE0 QhO Qcg QcR Qdy QaU Qch Qax Qao Qac QbD QU QG QQ QN QT Qaf QJ Qaa.

Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Definition YcCy(p:prog 64):=
match p with
|Dec k _ _(Seq _(Seq _(Seq _(DecCall _ _ f(Var Global tab::_)_))))=>
bool_decide(k=strlit "kb" /\f=strlit "htab_get" /\tab=strlit "bal_idx_stor")
|_=>false end.

Example storage_index_caller_checked:
YAm YcCy Yl2(YaCu(strlit "idx_start_storage")) /\
excludes_site(YhI YcCy Yl2)(fun _=>true)YbX=true /\
YcCy YbX=false /\YcCy index_body=true /\
YWL(strlit "idx_start_storage")=[YayL] /\
FLOOKUP Yi(strlit "idx_start_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(index_body,Comb[One;One;One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.
Theorem YaEu {F}(initial s en:state 64 F):
code initial=Yi ->reached QG.entry_call initial YbX s ->
reached YbX s index_body en ->
exists caller addr key,
reached YbX s YayL caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord key) /\
Ya en(strlit "addr")addr /\Ya en(strlit "key")key /\Yl en=Yl caller.
Proof.
intros Code Root At.
destruct storage_index_caller_checked as((Decl & Parents) & Allowed & Off & Mark & Only & Fn).
pose proof(YN _ _ Code _ _ Root)as C.
destruct(Ygb _ _ _ Decl Parents YbX s en index_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "idx_start_storage")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(Yc9 _ _ _ _ _ Code(Yn _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YWL(strlit "idx_start_storage")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_storage"=strlit "idx_start_storage" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"))]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a |- _=>destruct(Ye4 a(eq_sym H))as[addr ->]end.
match goal with H:snd(_,One)=shape_of k |- _=>destruct(Ye4 k(eq_sym H))as[key ->]end.
exists caller,addr,key;exact(conj Site(conj Addr(conj Key(conj eq_refl(conj eq_refl eq_refl))))).
Qed.
End Qaqr.

Module QamW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QhO QpJ Qcg Qag8 QaZ Qaad QbW5 Qazi QmM Qac Qax QN QT Qaf QJ Qaa QG QQ.

Definition Ydbg :=
match YB6 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YcbW :=
match Ydbg with Seq p _=>p|_=>Skip end.
Definition YbzH :=
match YcbW with If _ p _=>p|_=>Skip end.
Definition YdZJ :=
match Ydbg with Seq _ q=>q|_=>Skip end.
Definition Yfa9 : exp 64 :=
Cmp NotEqual(RField 0(Var Local(strlit "s2"))) (Const(n2w 0)).
Definition Yhcj : list(exp 64) :=
[Var Local(strlit "outer");Var Local(strlit "i")].
Definition Yah0(p:prog 64):=
match p with Dec k _ _ _=>bool_decide(k=strlit "icap")|_=>false end.
Definition YdZL := [binding_tail;seq_first;conditional_yes;declaration_tail].

Example storage_outer_inner_checked :
unique_route YdZL Yah0 YB6 YgD /\
scope_route YdZL Yah0 YbG.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example storage_outer_scan_scope:
scope_route YdZL Yah0 YbX.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YdZK :
YB6=DecCall(strlit "s2")(Comb[One;One;One])(strlit "htab_item")
Yhcj Ydbg.
Proof. reflexivity. Qed.

Lemma Yfbb :
Ydbg=Seq YcbW YdZJ.
Proof. reflexivity. Qed.

Lemma Yfba :
YcbW=If Yfa9 YbzH Skip.
Proof. reflexivity. Qed.

Lemma YdZM :
YbzH=Dec(strlit "inner")One(RField 2(Var Local(strlit "s2")))YgD.
Proof. reflexivity. Qed.

Local Abbreviation item_body:=(Yh guestFn_htab_item).
Local Opaque Yi guestAst.

Theorem Yc8j {F} scope(initial b scan:state 64 F):
scope_route YdZL Yah0 scope ->
code initial=Yi ->reached QG.entry_call initial scope b ->
reached scope b YgD scan ->
exists x en finish addr inner,
reached scope b YB6 x /\
(exists ls rt,QJ.entry_call x(strlit "htab_item")Yhcj item_body ls rt /\
en=set_locals ls(dec_clock x)) /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);addr;inner])),finish) /\
eval scan(RField 1(Var Local(strlit "s2")))=Some addr /\
FLOOKUP(locals scan)(strlit "inner")=Some inner /\
Yl scan=Yl x.
Proof.
intros Scope Code Root Site.
pose proof(YN _ _ Code _ _ Root)as C.
pose proof(proj1 storage_outer_inner_checked)as Route.
destruct(Ybxg _ _ _ _ _ _ _ _ Route Scope Code Root Site)
as(x & At & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3
& p4 & y4 & A4 & B4 & Id & End).
change(Some Ydbg=Some p1)in A1;injection A1 as <-.
change(Some YcbW=Some p2)in A2;injection A2 as <-.
change(Some YbzH=Some p3)in A3;injection A3 as <-.
change(Some YgD=Some p4)in A4;injection A4 as <-;subst y4.
rewrite YdZM in B4;inversion B4;subst.
rewrite Yfba in B3;inversion B3;subst.
rewrite Yfbb in B2;inversion B2;subst.
rewrite YdZK in B1;inversion B1;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;
rewrite(YN _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof H as Call;destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite(YN _ _ C _ _ At),item_decl in Look;
destruct(_ && _)%bool in Look;[injection Look as DeclBody Binds ReturnShape;subst body|discriminate Look]end.
match goal with Exec:evaluate(?p,?entry)=(Some(panSem.Return ?result),?z) |- _=>
pose proof Exec as Evaluated
end.
assert(Cx:code(set_locals ls(dec_clock x))=Yi)by exact(YN _ _ C _ _ At).
pose proof(YIJ item_body eq_refl _ _ _ Cx Evaluated)as Frame.
destruct(YcUT _ _ _ Evaluated)as[Empty|(addr & inner & Nonempty)].
+ lazymatch type of Empty with ?result=empty_item=>subst result end.
lazymatch goal with Test:eval _ Yfa9=Some(ValWord ?w) |- _=>
cbn[Yfa9 eval set_var set_locals locals empty_item]in Test;
rewrite FLOOKUP_UPDATE in Test;
change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as <-
end.
lazymatch goal with Branch:(if _ then YbzH else Skip)=YbzH |- _=>
change(Skip=YbzH)in Branch;rewrite YdZM in Branch;discriminate Branch
end.
+ lazymatch type of Nonempty with ?result=_=>subst result end.
match goal with Field:eval _(RField 2(Var Local(strlit "s2")))=Some ?v |- _=>
cbn[eval set_var set_locals locals]in Field;rewrite FLOOKUP_UPDATE in Field;injection Field as <-
end.
exists x,(set_locals ls(dec_clock x)),u,addr,inner.
split;[exact At|split;[exists ls;eexists;split;[exact Call|reflexivity]|]].
split;[eassumption|split;[|split]].
* cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
* cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* exact Frame.
Qed.
End QamW.

Module QaLf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaE0 QamW QhO QpJ QT3 QDf Qb2C QaU Qax QU QG QQ QN QT Qaf QJ Qaa.

Definition YcCA(p:prog 64):=
match p with
|DecCall _ _ f[Var Local k;_]_=>bool_decide(f=strlit "htab_item" /\k=strlit "inner")
|_=>false end.

Example storage_inner_bindings_checked:
forallb(YaE YcCA YOU)(functions guestAst)=true /\
forallb(YaE YbzF YOU)(functions guestAst)=true /\
excludes_before_gate Yah0 YcCA YOU YbX=true /\
excludes_before_gate Yah0 YbzF YOU YbX=true /\
local_path_check(strlit "inner")YOU YgD=true /\
local_path_check(strlit "s2")YOU YgD=true /\
YeS Yah0 QG.entry_call=[YgD] /\
YcCA Yi1=true /\YbzF YayL=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YdAW {F}(initial s:state 64 F)p:
code initial=Yi ->reached QG.entry_call initial p s ->
Yah0 p=true ->p=YgD.
Proof.
intros Code At Mark.
pose proof(Yc9 Yah0 QG.entry_call initial s p Code At Mark)as Member.
destruct storage_inner_bindings_checked as(_ & _ & _ & _ & _ & _ & Sites & _).
rewrite Sites in Member;destruct Member as[<-|[]];reflexivity.
Qed.
End QaLf.

Module QaPR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QamW QhO QagJ QKU QaI QT3 QDf Qax Qbi QU QN QT Qaf QJ Qaa.

Definition Yhci(p:prog 64):=
match p with
|DecCall _ _ f[Var Local k;_]_=>bool_decide(f=strlit "htab_item" /\k=strlit "outer")
|_=>false end.

Example storage_outer_binding_checked:
forallb(YaE Yhci YOU)(functions guestAst)=true /\
local_path_check(strlit "outer")YOU YsH=true /\
Yhci YB6=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yegi {F}(s x:state 64 F)tx tab:
code s=Yi ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
Yaj s tx 32 tab ->
reached YbX s YB6 x ->Ya x(strlit "outer")tab.
Proof.
intros Code Ts Slot At.
rewrite storage_tail_shape in At.
destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(p & u & Edge & Rest)].
- assert(Ne:Dec(strlit "outer")One Yaof YsH<>YB6)
by(rewrite YdZK;discriminate).
congruence.
- inversion Edge;subst.
match goal with Read:eval s Yaof=Some ?v |- _=>
change(eval s(YaHb "ts" 32)=Some v)in Read;
rewrite(YbGD s "ts" tx 32 tab Ts Slot)in Read;injection Read as <-
end.
destruct storage_outer_binding_checked as(Closed & Path & Mark).
unfold Ya.
rewrite(YaAe _ _ _ _(set_var(strlit "outer")(ValWord tab)s)Closed Code Path _ _ Rest Mark).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaPR.

Module QaOC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qazi QaI Qd0 Qgn QmG Qea Qbd QU QaX Qad QT Qar Qa4 QfJ QHy Qja QBA Qc9.
Open Scope N_scope.
Local Opaque evaluate.

Definition YeCm : exp 64 :=
Op Add[YeB 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)].

Lemma Yjjr {F}(s t:state 64 F)tab ord index leaf nodes ret:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->
Yaj s tab 48 ord ->memory s(Ye8 ord index)=Word leaf ->
Yaj s tab 40 nodes ->
evaluate(Ybgj,s)=(Some(panSem.Return ret),t) ->
exists key,ret=panSem.RStruct[ValWord(n2w 1);key;Val(memory s(YbJ nodes leaf(n2w 8)))].
Proof.
intros T I O Cell(Domain & Ptr)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl & u & Read & First & ->).
change(eval s(panLang.Load One Ycp4)=Some vl)in Read.
pose proof(YeCd _ _ _ _ _ T I O Cell vl Read)as ->.
set(a:=set_var(strlit "leaf")(ValWord leaf)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ First)as(stride & u2 & _ & Second & ->).
set(b:=set_var(strlit "stride")stride a)in *.
destruct(returned_decl _ _ _ _ _ _ _ Second)as(key & u3 & _ & Third & ->).
set(c:=set_var(strlit "keyp")key b)in *.
destruct(returned_decl _ _ _ _ _ _ _ Third)as(v & u4 & ReadValue & Return & ->).
assert(Tc:Ya c(strlit "t")tab)
by(apply Yav;[discriminate|apply Yav;[discriminate|apply Yav;[discriminate|exact T]]]).
assert(Lc:Ya c(strlit "leaf")leaf)
by(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(Address:eval c YeCm=Some(ValWord(YbJ nodes leaf(n2w 8)))).
{ unfold YeCm;cbn[eval extra.OPT_MMAP].
rewrite(Ydn c tab 40 nodes Tc Domain Ptr),Lc.
unfold YbJ.
change(Some(ValWord(nodes+(leaf*n2w 32+(n2w 8+n2w 0)))%w)=
Some(ValWord(nodes+(leaf*n2w 32+n2w 8))%w)).
now rewrite(proj1 WORD_ADD_0). }
change(eval c(panLang.Load One YeCm)=Some v)in ReadValue.
cbn[eval]in ReadValue;rewrite Address in ReadValue.
change(mem_load One(YbJ nodes leaf(n2w 8))(memaddrs s)(memory s)(structs s)=Some v)
in ReadValue.
cbn[mem_load mem_load_f]in ReadValue.
destruct(classical_dec _)in ReadValue;[injection ReadValue as <-|discriminate ReadValue].
rewrite evaluate_eqn in Return;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in Return.
unfold c in Return;cbn[set_var set_locals locals]in Return;rewrite !FLOOKUP_UPDATE in Return.
cbn in Return;destruct(_<=?_)in Return;[injection Return as <- _|discriminate Return].
exists key;reflexivity.
Qed.

Theorem YhbZ {F}(s t:state 64 F)tab count keys stride ord index leaf nodes ret:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->
Yaj s tab 24 count ->Yaj s tab 32 keys ->
Yaj s tab 8 stride ->Yaj s tab 48 ord ->
memory s(Ye8 ord index)=Word leaf ->Yaj s tab 40 nodes ->
evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/
(w2n index<w2n count /\ret=panSem.RStruct[ValWord(n2w 1);ValWord(keys+leaf*stride)%w;
Val(memory s(YbJ nodes leaf(n2w 8)))]).
Proof.
intros T I Count Keys Stride Order Cell Nodes Run.
destruct(Ybgk _ _ _ _ _ _ T I Count Run)as[Empty|(Index & Tail)];[now left|right].
destruct(Ycp5 _ _ _ _ _ _ _ _ _ T I Keys Stride Order Cell Tail)as(value & Key).
destruct(Yjjr _ _ _ _ _ _ _ _ T I Order Cell Nodes Tail)as(key & Value).
split;[exact Index|rewrite Key in Value;injection Value as <- ->;exact Key].
Qed.
End QaOC.

Module QaO9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcg QhO QpJ QaE0 QamW QaOC Qa4 Qar Qaad Qazi QaI Qea Qd0 Qgn QY Qac QbD Qlw QaD7 Qdp Qaq Qfp QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YhbY {F}(x:state 64 F)table_name index_name ls rt:
code x=Yi ->
QJ.entry_call x(strlit "htab_item")
[Var Local table_name;Var Local index_name](Yh guestFn_htab_item)ls rt ->
exists tab i,Ya x table_name tab /\
FLOOKUP ls(strlit "t")=Some(ValWord tab) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros Code(vals & Args & Look & Clock);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)table_name)as[a|]eqn:Base in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)index_name)as[v|]eqn:Idx in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite Code,item_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[|discriminate Look].
injection Look as <- <-;apply Bool.andb_true_iff in Shape as(_ & Scan);apply bool_decide_spec in Scan.
inversion Scan;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a |- _=>destruct(Ye4 a(eq_sym H))as[tab ->]end.
match goal with H:snd(_,One)=shape_of v |- _=>destruct(Ye4 v(eq_sym H))as(i & ->)end.
exists tab,i;split;[exact Base|split;reflexivity].
Qed.

Lemma Yfa1 {F}(x:state 64 F)table_name index_name ls rt tab:
code x=Yi ->Ya x table_name tab ->
QJ.entry_call x(strlit "htab_item")
[Var Local table_name;Var Local index_name](Yh guestFn_htab_item)ls rt ->
exists i,FLOOKUP ls(strlit "t")=Some(ValWord tab) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros Code Tab Call.
destruct(YhbY x table_name index_name ls rt Code Call)as(ptr & i & Ptr & Arg & Ord).
unfold Ya in Tab,Ptr;rewrite Tab in Ptr;injection Ptr as <-.
exists i;exact(conj Arg Ord).
Qed.
End QaO9.

Module QaPS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaqr QaE0 QamW QaLf QaPR QaO9 QaOC QhO QpJ Qar Qa4 QaI Qd0 Qea Qdp Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.




Definition YhcD {F}(s:state 64 F)outer ptr : Prop :=
let r:=table_arrays_at outer in
exists count index leaf,
Yaj s(Yv outer)24 count /\w2n index<w2n count /\
memory s(Ye8(array_order r)index)=Word leaf /\
memory s(YbJ(array_nodes r)leaf(n2w 8))=Word ptr.
End QaPS.

Module Qafv.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaE0 QhO Qcg QcR Qdy QaU Qch Qax Qao Qac QbD QU QG QQ QN QT Qaf QJ Qaa.

Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Qaqr QaE0 QaZT Qag8 QaZ QpJ.

Definition add_site:prog 64:=match YayL with
|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ a _)))=>a|_=>Skip end.
Definition Yww:=Yh guestFn_add_storage_write.
Example add_site_checked:
YAm Yblw Yl2(YaCu(strlit "add_storage_write")) /\
excludes_site(YhI Yblw Yl2)(fun _=>true)YbX=true /\
Yblw YbX=false /\Yblw Yww=true /\
YWL(strlit "add_storage_write")=[add_site] /\
FLOOKUP Yi(strlit "add_storage_write")=
Some([(strlit "addr",One);(strlit "slot",One);(strlit "idx",One);(strlit "new_value",Comb[One;One;One;One])],(Yww,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.
Theorem Yg2n {F} scope(initial s en:state 64 F):
excludes_site(YhI Yblw Yl2)(fun _=>true)scope=true ->Yblw scope=false ->
code initial=Yi ->reached QG.entry_call initial scope s ->
reached scope s Yww en ->
exists caller addr slot idx nv,
reached scope s add_site caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\
Ya en(strlit "addr")addr /\Ya en(strlit "slot")slot /\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\
FLOOKUP(locals en)(strlit "new_value")=Some nv /\shape_of nv=Comb[One;One;One;One] /\Yl en=Yl caller.
Proof.
intros Allowed Off Code Root At.
destruct add_site_checked as((Decl & Parents) & _ & _ & Mark & Only & Fn).
pose proof(YN _ _ Code _ _ Root)as C.
destruct(Ygb _ _ _ Decl Parents scope s en Yww C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "add_storage_write")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(Yc9 _ _ _ _ _ Code(Yn _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YWL(strlit "add_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "add_storage_write"=strlit "add_storage_write" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx");Var Local(strlit "post_v")]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "post_v")))as[pv|]eqn:Pv in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel;subst.
repeat match goal with H:list.LIST_REL _(_::_)(_::_)|- _=>inversion H;subst;clear H end.
match goal with H:snd(strlit "addr",One)=shape_of a |- _=>destruct(Ye4 a(eq_sym H))as[addr ->]end.
match goal with H:snd(strlit "slot",One)=shape_of k |- _=>destruct(Ye4 k(eq_sym H))as[slot ->]end.
match goal with H:snd(strlit "idx",One)=shape_of ix |- _=>destruct(Ye4 ix(eq_sym H))as[idx ->]end.
exists caller,addr,slot,idx,pv;split;[exact Site|split;[exact Addr|split;[exact Key|]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|reflexivity]]]]].
match goal with H:snd(strlit "new_value",_)=shape_of pv |- _=>exact(eq_sym H)end.
Qed.

Theorem YaS4 {F}(initial s en:state 64 F):
code initial=Yi ->reached QG.entry_call initial YbX s ->
reached YbX s Yww en ->
exists caller addr slot idx nv,
reached YbX s add_site caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\
Ya en(strlit "addr")addr /\Ya en(strlit "slot")slot /\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\
FLOOKUP(locals en)(strlit "new_value")=Some nv /\shape_of nv=Comb[One;One;One;One] /\Yl en=Yl caller.
Proof. exact(Yg2n YbX initial s en(proj1(proj2 add_site_checked)) (proj1(proj2(proj2 add_site_checked)))). Qed.

Definition add_mark(p:prog 64):bool:=match p with Call _ f _=>bool_decide(f=strlit "add_storage_write")|_=>false end.
Definition YdgQ:=[binding_tail;seq_first;conditional_yes;binding_tail;declaration_tail;binding_tail;conditional_yes].
Example add_route_checked:
unique_route YdgQ add_mark Yi1 add_site /\scope_route YdgQ add_mark YbX.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YfuV {F}(s u:state 64 F)k sh f args q b key:
child_run(DecCall k sh f args q)s b u ->key<>k ->(forall bd ls rt,QJ.entry_call s f args bd ls rt ->b=bd ->False) ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
intros Run Nk NotBody;inversion Run;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>exact(NotBody _ _ _ E eq_refl)end.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.



 
Theorem Yk3g {F} scope(initial s caller:state 64 F):
scope_route YdgQ add_mark scope ->
code initial=Yi ->reached QG.entry_call initial scope s ->
reached scope s add_site caller ->
exists c,reached scope s YayL c /\
FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals c)(strlit "s2") /\
FLOOKUP(locals caller)(strlit "e")=FLOOKUP(locals c)(strlit "e").
Proof.
intros SR Code Root Site.
pose proof(YN _ _ Code _ _ Root)as C.
destruct add_route_checked as(UR & _).
destruct(Ybxg _ _ _ _ _ _ _ _ UR SR Code Root Site)
as(x & At & b1 & u1 & D1 & R1 & b2 & u2 & D2 & R2 & b3 & u3 & D3 & R3 & b4 & u4 & D4 & R4 & b5 & u5 & D5 & R5 & b6 & u6 & D6 & R6 & b7 & u7 & D7 & R7 & Eb & Eu).
subst u7.
change(Some YcbR=Some b1)in D1;injection D1 as <-.
change(Some Yda8=Some b2)in D2;injection D2 as <-.
change(Some YayL=Some b3)in D3;injection D3 as <-.
assert(Site3:reached scope s YayL u3)
by(eapply reached_child;[eapply reached_child;[eapply reached_child;[exact At|exact R1]|exact R2]|exact R3]).
exists u3;split;[exact Site3|].
pose proof(YN _ _ C _ _ Site3)as C3.
lazymatch type of R4 with child_run ?p _ _ _=>pose(P4:=p)end.
vm_compute in D4;injection D4 as E4;subst b4.
vm_compute in D5;injection D5 as E5;subst b5.
vm_compute in D6;injection D6 as E6;subst b6.
vm_compute in D7;injection D7 as E7;subst b7.
assert(NotIdx:forall b ls rt vs,QJ.entry_call u3(strlit "idx_start_storage")vs b ls rt ->b=index_body).
{ intros b ls rt vs(vs' & _ & Look & _);unfold lookup_code in Look;rewrite C3 in Look.
destruct storage_index_caller_checked as(_ & _ & _ & _ & _ & Fn);rewrite Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _;reflexivity|discriminate Look]. }
assert(Sh4:exists sh args rem,YayL=DecCall(strlit "pre_v")sh(strlit "idx_start_storage")args(Dec(strlit "post_v")(Comb[One;One;One;One])
(panLang.Load(Comb[One;One;One;One])(RField 2(Var Local(strlit "e"))))
(DecCall(strlit "eq2")One(strlit "u256_eq")[Var Local(strlit "pre_v");Var Local(strlit "post_v")]
(If(Cmp asm.Equal(Var Local(strlit "eq2"))(Const(n2w 0)))add_site rem)))).
{ do 3 eexists;vm_compute;reflexivity. }
destruct Sh4 as(sh & args & rem & E).
pose proof R4 as R4o;rewrite E in R4.
assert(K4:forall key,key<>strlit "pre_v" ->FLOOKUP(locals u4)key=FLOOKUP(locals u3)key).
{ intros key Nk;apply(YfuV _ _ _ _ _ _ _ _ key R4 Nk).
intros bd ls rt En Eq;rewrite(NotIdx bd ls rt _ En)in Eq;vm_compute in Eq;discriminate Eq. }
assert(K5:forall key,key<>strlit "post_v" ->FLOOKUP(locals u5)key=FLOOKUP(locals u4)key).
{ intros key Nk;inversion R5;subst;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(C5:code u5=Yi).
{ assert(Site5:reached scope s _ u5)by(eapply reached_child;[eapply reached_child;[exact Site3|exact R4o]|exact R5]).
exact(YN _ _ C _ _ Site5). }
assert(K6:forall key,key<>strlit "eq2" ->FLOOKUP(locals u6)key=FLOOKUP(locals u5)key).
{ intros key Nk;apply(YfuV _ _ _ _ _ _ _ _ key R6 Nk).
intros bd ls rt(vs & _ & Look & _)Eq;unfold lookup_code in Look;rewrite C5 in Look.
destruct(FLOOKUP Yi(strlit "u256_eq"))as[[ps[bd' sh']]|]eqn:L in Look;[|discriminate Look].
destruct(_ && _)%bool in Look;[injection Look as Ebd _ _|discriminate Look].
vm_compute in L;injection L as _ Ebd' _;subst;vm_compute in Eq;discriminate Eq. }
assert(K7:caller=u6)by(inversion R7;subst;reflexivity).
rewrite K7.
split;[rewrite K6,K5,K4 by discriminate;reflexivity|rewrite K6,K5,K4 by discriminate;reflexivity].
Qed.






Definition YgSt:prog 64:=match YayL with
|DecCall _ _ _ _(Dec _ _ _(DecCall _ _ _ _(If _ _ b)))=>b|_=>Skip end.
Definition YTI:=Yh guestFn_remove_storage_write.
Definition YdRu(p:prog 64):=match p with
|DecCall _ _ f _(Seq _(Dec k _ _ _))=>bool_decide(f=strlit "htab_get" /\k=strlit "t")|_=>false end.
Example remove_site_checked:
YAm YdRu Yl2(YaCu(strlit "remove_storage_write")) /\
excludes_site(YhI YdRu Yl2)(fun _=>true)YbX=true /\
YdRu YbX=false /\YdRu YTI=true /\
YWL(strlit "remove_storage_write")=[YgSt] /\
FLOOKUP Yi(strlit "remove_storage_write")=
Some([(strlit "addr",One);(strlit "slot",One);(strlit "idx",One)],(YTI,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YcyJ {F}(initial s en:state 64 F):
code initial=Yi ->reached QG.entry_call initial YbX s ->
reached YbX s YTI en ->
exists caller addr slot idx,
reached YbX s YgSt caller /\
eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\
eval caller(RField 1(Var Local(strlit "e")))=Some(ValWord slot) /\
Ya en(strlit "addr")addr /\Ya en(strlit "slot")slot /\FLOOKUP(locals en)(strlit "idx")=Some(ValWord idx) /\
Yl en=Yl caller.
Proof.
intros Code Root At.
destruct remove_site_checked as((Decl & Parents) & Allowed & Off & Mark & Only & Fn).
pose proof(YN _ _ Code _ _ Root)as C.
destruct(Ygb _ _ _ Decl Parents YbX s en YTI C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "remove_storage_write")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(Yc9 _ _ _ _ _ Code(Yn _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YWL(strlit "remove_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "remove_storage_write"=strlit "remove_storage_write" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx")]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel;subst.
repeat match goal with H:list.LIST_REL _(_::_)(_::_)|- _=>inversion H;subst;clear H end.
match goal with H:snd(strlit "addr",One)=shape_of a |- _=>destruct(Ye4 a(eq_sym H))as[addr ->]end.
match goal with H:snd(strlit "slot",One)=shape_of k |- _=>destruct(Ye4 k(eq_sym H))as[slot ->]end.
match goal with H:snd(strlit "idx",One)=shape_of ix |- _=>destruct(Ye4 ix(eq_sym H))as[idx ->]end.
exists caller,addr,slot,idx;split;[exact Site|split;[exact Addr|split;[exact Key|]]].
split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
End Qafv.

Module QaYI.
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
Import Qvd QbhP.
Section Separated.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Fit:w2n buf+64<=dimword 64.
Hypothesis Away:(w2n a+8<=w2n buf \/w2n buf+64<=w2n a).
Hypothesis Writers:forall f(vs:list(panSem.v 64))body ls rt en u val,
(Qvd.index_pre_reader f \/f=strlit "htab_set") ->lookup_code Yi f vs=Some(body,(ls,rt)) ->
reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(Yhh storage)u ->
exists hp,Yo u hp /\w2n a+8<=w2n hp<=w2n Yy.
Local Abbreviation pending := (Yj85 root start a buf).






End Separated.
End QaYI.

Module QaPT.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Import Qaqr QaE0 QamW QaLf QaPR QaO9 QaOC QhO QpJ Qar Qa4 QaI.
Import Qd0 Qea Qdp Qac QU QG QQ QN QT Qaf QJ Qaa.
Import QaPS Qafv QfL Qdk QlE Qmx QVm Qaja QfJ.
Import QHy QBA Qds Qja QgP Qc9 Qgn Qaq Qagu.
Import Parameters.

Import QaYI Qvd Qew.

Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition frame_cells {F}(s:state 64 F)(X:word 64->N->Prop)(a:word 64):=
exists heap rows R out acc s0,Yfd X s0 s heap rows R out /\YiX s heap acc rows R X /\
((exists b n,Yuv rows R X b n /\YA b n a) \/
exists ks ns ord half c k,accounts_at s heap acc(Yuv rows R X)(YE3 rows)ks ns ord half /\
Ytq acc ks ns ord(2*half)24 c k /\YA c k a).

 








 
End QaPT.

Module QaC3.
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
Import Parameters SourceSemantics.

Import Parameters.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi.
Import Qbc QbN Q5e QcE Qf2 QaY Q3T QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QrJ QfB QDS QrA QakP QTJ QTU.
Import QT4 QUC Qals Qar Qcd QlE QrC Q4D QF6 QXu Qjo QkQ.
Import QeE Qs5 Qe0 Qh6 Qa4 Qbd Qea Qmx QFL QgP Qja QaI.
Import Qc9 Qds QQ QQq Qti QwR QakA Q23 Qala QaiQ QbI Qco.
Import QfL Qe2 Qdk Qo0 QkA QfJ QBA QcD QakQ QajT QbT QJ.
Import Qaf QbJ QG Qac Qg0 QiA Qzl QYj Qim.
Import Qat Qfe QgM QUh QFe QWF QXE QakB QNM Qmy.
Import QhU QdK QaS Qoi Q6e Qay QaH QuL Qme Qfi.
Import Qb6 QmE Qgn QgV QaC QmG Qa7 Qap Qdl Qik Qk9 Qgk.
Import QkN Qid QlN QsR QuM Qd0 QnO QwW QHY QLC Qa0 Qex.
Import Q7t QajA QwH Qki Q2i QagC Q2w Qjd Qk3 Q0N Qak1.
Import QxH Qdx QnG Qfu Qah6 QZa Qvx Q1D QHa Q1g QiL Q27.
Import QIC Q2V Q4p Q4q Q5B QJ1 Q1h QlD QYM QYB.
Import Qaas Qmi QkU Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5.
Import QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz.
Import Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF.
Import QMs QsO QmM QPv QOV QPI Qtc QPJ QxJ QJ0 Qf4.
Import QeQ QNv QPp QP0 Qra QPK QQz QaG QQo Qgr QaA.
Import Qa9 QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml.
Import QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp Qli.
Import Qaoc Qani Qaec QGK QKv Qad1 QabT QOt.
Import QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QnD.
Import QBo QUQ Qbf Q7F QamJ QaaM QaO Qag Qcv QaP QbL.
Import Qfw QdF Qc7 Qbl QcG QkH Qai QbG Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR Qlh Qh3 Qi5 Qda QiE QhT QlS.
Import Qlx QlU Qhg QjT Qls QlW QlX Qlw Qdp.
Import QmB Qnd Qud Qbs Qlm QtH Qq8 Qgt Q7T QnP Q5m.
Import Qapy QaqI QI7 QzT Qkr QiG Qqq QIJ QNn QSp QSB QO7.
Import Qde Qe4 QarI QaW QcN QPj QRU QRf QS5 QUT Qao6.
Import QOX QNq Qmo QfI Qfo Qei Qax QagD Qao Qch QDf QLZ.
Import QaZ QbB QarK Qasg Qab Qr1 QXW Qew QxM.
Import QbU Qbw ProtectedGlobal Qd3 Q94 Qam QcQ QadL Qag8 Q0O.
Import Qaad QafY Qo2 Qapl Q75 Qaqh QbD QpL QqR Qa8 Ql8.
Import Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ QBH QbF Qft.
Import Qkp QnN QnS Qac1 QiW QhO Qalt QdS Qakc Qagu QXM QXj.
Import Q3S QaQY QdR QaT.
Import QkP Qaw Qbb QhD QaQl QaRJ QeB QaRA Qeb Qaym.
Import QLU Qbm Qbx QwO QbM Qbn QjS Qk2 Qfv QaOB QaJK Q3n.
Import Qdr QapV Qazj QM0 QaHT Q21 QaDm Qvd Qbi QaQ1 QzP.
Import QaJI QaJJ QaII QaNS QKs Q9o QaC2 QasJ QKy QaHV QaDK Qsz.
Import QaCc Qjc QV0 QeS QmZ QhP QbP Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2.
Import QeK QdQ Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qnm Qlt Qjl Qoo Qog Qna QoO QoN QpC QoP QoV.
Import Qoe QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR.
Import Qk0 QiB QaN QcA Qcu Qf9 QfE Qrv Qpw Qn3 Qp3 QMi.
Import QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv QxU QBB QCl.
Import QBU QlA Qct Qb0 Qg1 QRB Qiz QSS QiZ QJW Q51 QsL.
Import Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK QdV QfT QcT QpO Qpn QkX.
Import QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev Qd4.
Import QcF Q34 Q4Y QGp Q4r QjW Q0c Q5b Qaat Qjb QbW.
Import Qcb Qi4 Q9b QfV Qfh QgL Qgu Qby Qba Qbk Qfz Qfj.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz Qef QdD Qdo.
Import Qc8 Qfl Qez Qe8 QfH QfK Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe.
Import Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qg3 Qf5 QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qaz Qfd Qe3.
Import Qb4 Qfy QaD QcV Qhy Qb5 QbX QfS Qcq Qii Qjx Qdw.
Import QfN QfW Qcs Qjk QgJ QcP QaKz Qamo QXN Qip QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT QhQ QbK Qs1.
Import QabY QOY QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 QaPM QaPN.
Import QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm QgF QcL.
Import QjZ Qas7 Qiq QQh Ql7 QA4 QFT QagF Qaw1 Qqh Qazk.
Import QanY QajU QaUv QaWN QcX QaQ3 QaMS QaMJ QyO Qs8 QnT.
Import Qoj QJM QJD Qou QvJ QKk QKa Q7Q Qcz QaKc Qcn QaKw.
Import Qbg Qmd Q6N QatJ QtX QN9 QaAi Qaqr QaE0 QamW QaLf QaPR.
Import QaO9 QaOC QpJ QaPS Qafv QaYI QaPT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).

 
Definition Yf85 rows(R X:word 64->N->Prop)acc ks ns ord half(b:word 64)n:=
Yuv rows R X b n \/Ytq acc ks ns ord(2*half)24 b n.




 



 



 



 
End QaC3.

Module QaPa.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi.
Import Qbc QbN Q5e QcE Qf2 QaY Q3T QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QrJ QfB QDS QrA QakP QTJ QTU.
Import QT4 QUC Qals Qar Qcd QlE QrC Q4D QF6 QXu Qjo QkQ.
Import QeE Qs5 Qe0 Qh6 Qa4 Qbd Qea Qmx QFL QgP Qja QaI.
Import Qc9 Qds QQ QQq Qti QwR QakA Q23 Qala QaiQ QbI Qco.
Import QfL Qe2 Qdk Qo0 QkA QfJ QBA QcD QakQ QajT QbT QJ.
Import Qaf QbJ QG Qac Qg0 QiA Qzl QYj Qim.
Import Qat Qfe QgM QUh QFe QWF QXE QakB QNM Qmy.
Import QhU QdK QaS Qoi Q6e Qay QaH QuL Qme Qfi.
Import Qb6 QmE Qgn QgV QaC QmG Qa7 Qap Qdl Qik Qk9 Qgk.
Import QkN Qid QlN QsR QuM Qd0 QnO QwW QHY QLC Qa0 Qex.
Import Q7t QajA QwH Qki Q2i QagC Q2w Qjd Qk3 Q0N Qak1.
Import QxH Qdx QnG Qfu Qah6 QZa Qvx Q1D QHa Q1g QiL Q27.
Import QIC Q2V Q4p Q4q Q5B QJ1 Q1h QlD QYM QYB.
Import Qaas Qmi QkU Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5.
Import QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz.
Import Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF.
Import QMs QsO QmM QPv QOV QPI Qtc QPJ QxJ QJ0 Qf4.
Import QeQ QNv QPp QP0 Qra QPK QQz QaG QQo Qgr QaA.
Import Qa9 QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml.
Import QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp Qli.
Import Qaoc Qani Qaec QGK QKv Qad1 QabT QOt.
Import QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QnD.
Import QBo QUQ Qbf Q7F QamJ QaaM QaO Qag Qcv QaP QbL.
Import Qfw QdF Qc7 Qbl QcG QkH Qai QbG Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR Qlh Qh3 Qi5 Qda QiE QhT QlS.
Import Qlx QlU Qhg QjT Qls QlW QlX Qlw Qdp.
Import QmB Qnd Qud Qbs Qlm QtH Qq8 Qgt Q7T QnP Q5m.
Import Qapy QaqI QI7 QzT Qkr QiG Qqq QIJ QNn QSp QSB QO7.
Import Qde Qe4 QarI QaW QcN QPj QRU QRf QS5 QUT Qao6.
Import QOX QNq Qmo QfI Qfo Qei Qax QagD Qao Qch QDf QLZ.
Import QaZ QbB QarK Qasg Qab Qr1 QXW Qew QxM.
Import QbU Qbw ProtectedGlobal Qd3 Q94 Qam QcQ QadL Qag8 Q0O.
Import Qaad QafY Qo2 Qapl Q75 Qaqh QbD QpL QqR Qa8 Ql8.
Import Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ QBH QbF Qft.
Import Qkp QnN QnS Qac1 QiW QhO Qalt QdS Qakc Qagu QXM QXj.
Import Q3S QaQY QdR QaT.
Import QkP Qaw Qbb QhD QaQl QaRJ QeB QaRA Qeb Qaym.
Import QLU Qbm Qbx QwO QbM Qbn QjS Qk2 Qfv QaOB QaJK Q3n.
Import Qdr QapV Qazj QM0 QaHT Q21 QaDm Qvd Qbi QaQ1 QzP.
Import QaJI QaJJ QaII QaNS QKs Q9o QaC2 QasJ QKy QaHV QaDK Qsz.
Import QaCc Qjc QV0 QeS QmZ QhP QbP Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2.
Import QeK QdQ Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qnm Qlt Qjl Qoo Qog Qna QoO QoN QpC QoP QoV.
Import Qoe QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR.
Import Qk0 QiB QaN QcA Qcu Qf9 QfE Qrv Qpw Qn3 Qp3 QMi.
Import QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv QxU QBB QCl.
Import QBU QlA Qct Qb0 Qg1 QRB Qiz QSS QiZ QJW Q51 QsL.
Import Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK QdV QfT QcT QpO Qpn QkX.
Import QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev Qd4.
Import QcF Q34 Q4Y QGp Q4r QjW Q0c Q5b Qaat Qjb QbW.
Import Qcb Qi4 Q9b QfV Qfh QgL Qgu Qby Qba Qbk Qfz Qfj.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz Qef QdD Qdo.
Import Qc8 Qfl Qez Qe8 QfH QfK Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe.
Import Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qg3 Qf5 QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qaz Qfd Qe3.
Import Qb4 Qfy QaD QcV Qhy Qb5 QbX QfS Qcq Qii Qjx Qdw.
Import QfN QfW Qcs Qjk QgJ QcP QaKz Qamo QXN Qip QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT QhQ QbK Qs1.
Import QabY QOY QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 QaPM QaPN.
Import QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm QgF QcL.
Import QjZ Qas7 Qiq QQh Ql7 QA4 QFT QagF Qaw1 Qqh Qazk.
Import QanY QajU QaUv QaWN QcX QaQ3 QaMS QaMJ QyO Qs8 QnT.
Import Qoj QJM QJD Qou QvJ QKk QKa Q7Q Qcz QaKc Qcn QaKw.
Import Qbg Qmd Q6N QatJ QtX QN9 QaAi Qaqr QaE0 QamW QaLf QaPR.
Import QaO9 QaOC QpJ QaPS Qafv QaYI QaPT QaC3.
Import QFq Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YXt:word 64->table_instance->Prop:=fun _ _=>False.
Definition YaXx(out b:word 64)(n:N):=b=out /\n=96.

Lemma YcVW {F}(s:state 64 F)tab ks ns ord pos size stride cap c k:
YdP s tab ks ns ord pos size stride cap ->Ytq tab ks ns ord cap stride c k ->
w2n tab<=w2n c /\w2n c+k<=w2n ord+(cap+1)*8.
Proof.
intros((TR & NR & OR) & K & KR & _)Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

 
Lemma YdtA {F} X(t:state 64 F)stop out:
Yo t stop ->aligned 3 stop ->w2n stop<=w2n Yy ->88<=w2n out ->w2n out+96<=w2n stop ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n stop /\YS b n out 96) ->
Yfd X t t stop YXt(YaXx out)out.
Proof.
intros H Al Lim Lo Hi XB.
split;[split;[split;[intros rec r[]|intros rec r rec' r' []]|split]|].
- intros b n Xb;destruct(XB b n Xb)as(B1 & B2 & B3 & B4);split;[exact B1|split;[exact B2|split;[exact B3|split]]].
+ intros b' n'(-> & ->);exact B4.
+ intros rec r[].
- intros b n a _ _;reflexivity.
- split;[intros b n(-> & ->);lia|split;[intros l d u c(_ & Bad);discriminate Bad|split;[|split;[intros l(_ & Bad);discriminate Bad|]]]].
+ intros b n b' n'(-> & ->)(-> & ->);left;split;reflexivity.
+ split;[split;reflexivity|split;[exact H|split;[exact Al|exact Lim]]].
Qed.

 



 



 
End QaPa.

Module QaZ0.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi.
Import Qbc QbN Q5e QcE Qf2 QaY Q3T QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QrJ QfB QDS QrA QakP QTJ QTU.
Import QT4 QUC Qals Qar Qcd QlE QrC Q4D QF6 QXu Qjo QkQ.
Import QeE Qs5 Qe0 Qh6 Qa4 Qbd Qea Qmx QFL QgP Qja QaI.
Import Qc9 Qds QQ QQq Qti QwR QakA Q23 Qala QaiQ QbI Qco.
Import QfL Qe2 Qdk Qo0 QkA QfJ QBA QcD QakQ QajT QbT QJ.
Import Qaf QbJ QG Qac Qg0 QiA Qzl QYj Qim.
Import Qat Qfe QgM QUh QFe QWF QXE QakB QNM Qmy.
Import QhU QdK QaS Qoi Q6e Qay QaH QuL Qme Qfi.
Import Qb6 QmE Qgn QgV QaC QmG Qa7 Qap Qdl Qik Qk9 Qgk.
Import QkN Qid QlN QsR QuM Qd0 QnO QwW QHY QLC Qa0 Qex.
Import Q7t QajA QwH Qki Q2i QagC Q2w Qjd Qk3 Q0N Qak1.
Import QxH Qdx QnG Qfu Qah6 QZa Qvx Q1D QHa Q1g QiL Q27.
Import QIC Q2V Q4p Q4q Q5B QJ1 Q1h QlD QYM QYB.
Import Qaas Qmi QkU Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5.
Import QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz.
Import Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF.
Import QMs QsO QmM QPv QOV QPI Qtc QPJ QxJ QJ0 Qf4.
Import QeQ QNv QPp QP0 Qra QPK QQz QaG QQo Qgr QaA.
Import Qa9 QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml.
Import QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp Qli.
Import Qaoc Qani Qaec QGK QKv Qad1 QabT QOt.
Import QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QnD.
Import QBo QUQ Qbf Q7F QamJ QaaM QaO Qag Qcv QaP QbL.
Import Qfw QdF Qc7 Qbl QcG QkH Qai QbG Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR Qlh Qh3 Qi5 Qda QiE QhT QlS.
Import Qlx QlU Qhg QjT Qls QlW QlX Qlw Qdp.
Import QmB Qnd Qud Qbs Qlm QtH Qq8 Qgt Q7T QnP Q5m.
Import Qapy QaqI QI7 QzT Qkr QiG Qqq QIJ QNn QSp QSB QO7.
Import Qde Qe4 QarI QaW QcN QPj QRU QRf QS5 QUT Qao6.
Import QOX QNq Qmo QfI Qfo Qei Qax QagD Qao Qch QDf QLZ.
Import QaZ QbB QarK Qasg Qab Qr1 QXW Qew QxM.
Import QbU Qbw ProtectedGlobal Qd3 Q94 Qam QcQ QadL Qag8 Q0O.
Import Qaad QafY Qo2 Qapl Q75 Qaqh QbD QpL QqR Qa8 Ql8.
Import Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ QBH QbF Qft.
Import Qkp QnN QnS Qac1 QiW QhO Qalt QdS Qakc Qagu QXM QXj.
Import Q3S QaQY QdR QaT.
Import QkP Qaw Qbb QhD QaQl QaRJ QeB QaRA Qeb Qaym.
Import QLU Qbm Qbx QwO QbM Qbn QjS Qk2 Qfv QaOB QaJK Q3n.
Import Qdr QapV Qazj QM0 QaHT Q21 QaDm Qvd Qbi QaQ1 QzP.
Import QaJI QaJJ QaII QaNS QKs Q9o QaC2 QasJ QKy QaHV QaDK Qsz.
Import QaCc Qjc QV0 QeS QmZ QhP QbP Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2.
Import QeK QdQ Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qnm Qlt Qjl Qoo Qog Qna QoO QoN QpC QoP QoV.
Import Qoe QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR.
Import Qk0 QiB QaN QcA Qcu Qf9 QfE Qrv Qpw Qn3 Qp3 QMi.
Import QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv QxU QBB QCl.
Import QBU QlA Qct Qb0 Qg1 QRB Qiz QSS QiZ QJW Q51 QsL.
Import Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK QdV QfT QcT QpO Qpn QkX.
Import QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev Qd4.
Import QcF Q34 Q4Y QGp Q4r QjW Q0c Q5b Qaat Qjb QbW.
Import Qcb Qi4 Q9b QfV Qfh QgL Qgu Qby Qba Qbk Qfz Qfj.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz Qef QdD Qdo.
Import Qc8 Qfl Qez Qe8 QfH QfK Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe.
Import Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qg3 Qf5 QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qaz Qfd Qe3.
Import Qb4 Qfy QaD QcV Qhy Qb5 QbX QfS Qcq Qii Qjx Qdw.
Import QfN QfW Qcs Qjk QgJ QcP QaKz Qamo QXN Qip QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT QhQ QbK Qs1.
Import QabY QOY QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 QaPM QaPN.
Import QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm QgF QcL.
Import QjZ Qas7 Qiq QQh Ql7 QA4 QFT QagF Qaw1 Qqh Qazk.
Import QanY QajU QaUv QaWN QcX QaQ3 QaMS QaMJ QyO Qs8 QnT.
Import Qoj QJM QJD Qou QvJ QKk QKa Q7Q Qcz QaKc Qcn QaKw.
Import Qbg Qmd Q6N QatJ QtX QN9 QaAi Qaqr QaE0 QamW QaLf QaPR.
Import QaO9 QaOC QpJ QaPS Qafv QaYI QaPT QaC3.
Import QFq Qas QaPa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition no_regions(b:word 64)(n:N):Prop:=False.

 



 



 



 
End QaZ0.

Module QacD.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi.
Import Qbc QbN Q5e QcE Qf2 QaY Q3T QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QrJ QfB QDS QrA QakP QTJ QTU.
Import QT4 QUC Qals Qar Qcd QlE QrC Q4D QF6 QXu Qjo QkQ.
Import QeE Qs5 Qe0 Qh6 Qa4 Qbd Qea Qmx QFL QgP Qja QaI.
Import Qc9 Qds QQ QQq Qti QwR QakA Q23 Qala QaiQ QbI Qco.
Import QfL Qe2 Qdk Qo0 QkA QfJ QBA QcD QakQ QajT QbT QJ.
Import Qaf QbJ QG Qac Qg0 QiA Qzl QYj Qim.
Import Qat Qfe QgM QUh QFe QWF QXE QakB QNM Qmy.
Import QhU QdK QaS Qoi Q6e Qay QaH QuL Qme Qfi.
Import Qb6 QmE Qgn QgV QaC QmG Qa7 Qap Qdl Qik Qk9 Qgk.
Import QkN Qid QlN QsR QuM Qd0 QnO QwW QHY QLC Qa0 Qex.
Import Q7t QajA QwH Qki Q2i QagC Q2w Qjd Qk3 Q0N Qak1.
Import QxH Qdx QnG Qfu Qah6 QZa Qvx Q1D QHa Q1g QiL Q27.
Import QIC Q2V Q4p Q4q Q5B QJ1 Q1h QlD QYM QYB.
Import Qaas Qmi QkU Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5.
Import QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz.
Import Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF.
Import QMs QsO QmM QPv QOV QPI Qtc QPJ QxJ QJ0 Qf4.
Import QeQ QNv QPp QP0 Qra QPK QQz QaG QQo Qgr QaA.
Import Qa9 QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml.
Import QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp Qli.
Import Qaoc Qani Qaec QGK QKv Qad1 QabT QOt.
Import QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QnD.
Import QBo QUQ Qbf Q7F QamJ QaaM QaO Qag Qcv QaP QbL.
Import Qfw QdF Qc7 Qbl QcG QkH Qai QbG Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR Qlh Qh3 Qi5 Qda QiE QhT QlS.
Import Qlx QlU Qhg QjT Qls QlW QlX Qlw Qdp.
Import QmB Qnd Qud Qbs Qlm QtH Qq8 Qgt Q7T QnP Q5m.
Import Qapy QaqI QI7 QzT Qkr QiG Qqq QIJ QNn QSp QSB QO7.
Import Qde Qe4 QarI QaW QcN QPj QRU QRf QS5 QUT Qao6.
Import QOX QNq Qmo QfI Qfo Qei Qax QagD Qao Qch QDf QLZ.
Import QaZ QbB QarK Qasg Qab Qr1 QXW Qew QxM.
Import QbU Qbw ProtectedGlobal Qd3 Q94 Qam QcQ QadL Qag8 Q0O.
Import Qaad QafY Qo2 Qapl Q75 Qaqh QbD QpL QqR Qa8 Ql8.
Import Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ QBH QbF Qft.
Import Qkp QnN QnS Qac1 QiW QhO Qalt QdS Qakc Qagu QXM QXj.
Import Q3S QaQY QdR QaT.
Import QkP Qaw Qbb QhD QaQl QaRJ QeB QaRA Qeb Qaym.
Import QLU Qbm Qbx QwO QbM Qbn QjS Qk2 Qfv QaOB QaJK Q3n.
Import Qdr QapV Qazj QM0 QaHT Q21 QaDm Qvd Qbi QaQ1 QzP.
Import QaJI QaJJ QaII QaNS QKs Q9o QaC2 QasJ QKy QaHV QaDK Qsz.
Import QaCc Qjc QV0 QeS QmZ QhP QbP Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2.
Import QeK QdQ Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qnm Qlt Qjl Qoo Qog Qna QoO QoN QpC QoP QoV.
Import Qoe QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR.
Import Qk0 QiB QaN QcA Qcu Qf9 QfE Qrv Qpw Qn3 Qp3 QMi.
Import QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv QxU QBB QCl.
Import QBU QlA Qct Qb0 Qg1 QRB Qiz QSS QiZ QJW Q51 QsL.
Import Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK QdV QfT QcT QpO Qpn QkX.
Import QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev Qd4.
Import QcF Q34 Q4Y QGp Q4r QjW Q0c Q5b Qaat Qjb QbW.
Import Qcb Qi4 Q9b QfV Qfh QgL Qgu Qby Qba Qbk Qfz Qfj.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz Qef QdD Qdo.
Import Qc8 Qfl Qez Qe8 QfH QfK Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe.
Import Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qg3 Qf5 QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qaz Qfd Qe3.
Import Qb4 Qfy QaD QcV Qhy Qb5 QbX QfS Qcq Qii Qjx Qdw.
Import QfN QfW Qcs Qjk QgJ QcP QaKz Qamo QXN Qip QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT QhQ QbK Qs1.
Import QabY QOY QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 QaPM QaPN.
Import QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm QgF QcL.
Import QjZ Qas7 Qiq QQh Ql7 QA4 QFT QagF Qaw1 Qqh Qazk.
Import QanY QajU QaUv QaWN QcX QaQ3 QaMS QaMJ QyO Qs8 QnT.
Import Qoj QJM QJD Qou QvJ QKk QKa Q7Q Qcz QaKc Qcn QaKw.
Import Qbg Qmd Q6N QatJ QtX QN9 QaAi Qaqr QaE0 QamW QaLf QaPR.
Import QaO9 QaOC QpJ QaPS Qafv QaYI QaPT QaC3.
Import QFq Qas QaPa.
Import QaZ0 Qox Qsw Qa1 QaK Qca Qbj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YatM {F}(X:word 64->N->Prop)(buf lo floor:word 64)(st:state 64 F):=
exists heap acc ks ns ord half ix,Yo st heap /\aligned 3 heap /\w2n floor<=w2n heap /\w2n heap<=w2n Yy /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n floor) /\
FLOOKUP(globals st)(strlit "bal_accounts")=Some(ValWord acc) /\sourceBase<=w2n acc /\
accounts_at st heap acc(Yuv YXt no_regions X)(YE3 YXt)ks ns ord half /\
(forall c k,Ytq acc ks ns ord(2*half)24 c k ->w2n lo<=w2n c /\w2n c+k<=w2n floor) /\
FLOOKUP(globals st)(Yae true)=Some(ValWord(Yv ix)) /\Yas ix=60 /\
Yay st heap ix /\(forall c k,YV ix c k ->w2n lo<=w2n c /\w2n c+k<=w2n floor) /\
Yat(YtV(Yf85 YXt no_regions X acc ks ns ord half)buf)ix.




Theorem YdXP {F}(t:state 64 F)lo buf stop X:
initialized_builder_tables t lo buf Yvp ->sourceBase<=w2n lo ->
Yo t stop ->aligned 3 stop ->w2n buf+64<=w2n stop ->w2n stop<=w2n Yy ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n lo) ->
YatM X buf lo buf t.
Proof.
intros Init Low Ptr At BH Top XB.
cbn[initialized_builder_tables Yvp builder_name builder_size builder_stride]in Init.
destruct Init as(stop1 & GA & R1 & E1 & stop2 & _ & R2 & _ & stop3 & GI & R3 & E3 & Last).
destruct E1 as(ks & ns & ord & half & Lay & Hd & Em & Mn & Ak & An & Ao & End & _).
assert(Older:forall b n,Yuv YXt no_regions X b n ->w2n b+n<=w2n lo).
{ intros b n[[]|[Xb|(rec & r & [] & _)]];destruct(XB b n Xb)as(_ & _ & B3);exact B3. }
assert(AT:accounts_at t stop lo(Yuv YXt no_regions X)(YE3 YXt)ks ns ord half).
{ left;split;[exact Lay|split;[exact Hd|split;[exact Em|split;[exact Mn|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
apply Y6C;intros b n O c k A.
destruct(YcVW t lo ks ns ord _ 20 24 _ c k Lay A)as(A1 & A2).
pose proof(Older b n O);unfold YS;lia. }
destruct E3 as(ks' & ns' & ord' & half' & Lay' & Hd' & Em' & Mn' & Ak' & An' & Ao' & End' & _).
set(ix:=Build_table_instance stop2 60 8(Build_table_arrays ks' ns' ord' half')).
assert(Ready:Yay t stop ix).
{ split;[cbn;unfold sourceBase in *;lia|split;[left;right;right;right;reflexivity|split;[cbn;lia|]]].
refine(conj Mn'(conj Ak'(conj An'(conj Ao'(conj _(or_introl(conj Lay'(conj Hd' Em')))))))).
change(w2n ord'+(2*half'+1)*8<=w2n stop);lia. }
assert(IxSpan:forall c k,YV ix c k ->w2n stop2<=w2n c /\w2n c+k<=w2n stop3).
{ intros c k S;destruct(YcVW t stop2 ks' ns' ord'(n2w 0)60 64(2*half')c k Lay' S)as(S1 & S2);split;[exact S1|lia]. }
exists stop,lo,ks,ns,ord,half,ix.
split;[exact Ptr|split;[exact At|split;[lia|split;[exact Top|split]]]].
{ intros b n Xb;destruct(XB b n Xb)as(B1 & B2 & B3);split;[exact B1|split;[exact B2|lia]]. }
split;[exact GA|split;[exact Low|split;[exact AT|split]]].
{ intros c k A;destruct(YcVW t lo ks ns ord _ 20 24 _ c k Lay A)as(A1 & A2);split;lia. }
split;[exact GI|split;[reflexivity|split;[exact Ready|split]]].
{ intros c k S;destruct(IxSpan c k S)as(S1 & S2);split;lia. }
intros b n c k[[P|A]|(-> & ->)]S;destruct(IxSpan c k S)as(S1 & S2);unfold YS.
- pose proof(Older b n P);lia.
- destruct(YcVW t lo ks ns ord _ 20 24 _ b n Lay A)as(A1 & A2);lia.
- lia.
Qed.

 
Theorem Yldv {F} X buf lo floor(s t:state 64 F):
YatM X buf lo floor s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
(forall hp,Yo s hp ->exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy) ->
(forall a,w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->
YatM X buf lo floor t.
Proof.
intros(heap & acc & ks & ns & ord & half & ix & H & Al & FH & Lim & XB & GA & Base & AT & ASpan & GI & W & Ready & ISpan & Sep)
Dom Be KA KI Heap Keep.
destruct(Heap heap H)as(stop & Ht & At & (Grow & Top)).
exists stop,acc,ks,ns,ord,half,ix;split;[exact Ht|split;[exact At|split;[lia|split;[exact Top|split;[exact XB|]]]]].
split;[rewrite KA;exact GA|split;[exact Base|split;[|split;[exact ASpan|split;[rewrite KI;exact GI|split;[exact W|split;[|split;[exact ISpan|exact Sep]]]]]]]].
- apply(Y66 s t heap stop acc _ _ _ _ ks ns ord half AT Grow Dom Be);[| |intros v V;exact V].
+ intros c k a A Cell;destruct(ASpan c k A)as(A1 & A2);apply Keep;unfold YA in Cell;lia.
+ destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sp)|(pos & next & Sp & _)];exact Sp.
- apply(Yanz s t heap stop ix Ready Grow Dom Be).
intros c k a S Cell;destruct(ISpan c k S)as(S1 & S2);apply Keep;unfold YA in Cell;lia.
Qed.

 
End QacD.

Module QB8.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi.
Import Qbc QbN Q5e QcE Qf2 QaY Q3T QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QrJ QfB QDS QrA QakP QTJ QTU.
Import QT4 QUC Qals Qar Qcd QlE QrC Q4D QF6 QXu Qjo QkQ.
Import QeE Qs5 Qe0 Qh6 Qa4 Qbd Qea Qmx QFL QgP Qja QaI.
Import Qc9 Qds QQ QQq Qti QwR QakA Q23 Qala QaiQ QbI Qco.
Import QfL Qe2 Qdk Qo0 QkA QfJ QBA QcD QakQ QajT QbT QJ.
Import Qaf QbJ QG Qac Qg0 QiA Qzl QYj Qim.
Import Qat Qfe QgM QUh QFe QWF QXE QakB QNM Qmy.
Import QhU QdK QaS Qoi Q6e Qay QaH QuL Qme Qfi.
Import Qb6 QmE Qgn QgV QaC QmG Qa7 Qap Qdl Qik Qk9 Qgk.
Import QkN Qid QlN QsR QuM Qd0 QnO QwW QHY QLC Qa0 Qex.
Import Q7t QajA QwH Qki Q2i QagC Q2w Qjd Qk3 Q0N Qak1.
Import QxH Qdx QnG Qfu Qah6 QZa Qvx Q1D QHa Q1g QiL Q27.
Import QIC Q2V Q4p Q4q Q5B QJ1 Q1h QlD QYM QYB.
Import Qaas Qmi QkU Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5.
Import QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz.
Import Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF.
Import QMs QsO QmM QPv QOV QPI Qtc QPJ QxJ QJ0 Qf4.
Import QeQ QNv QPp QP0 Qra QPK QQz QaG QQo Qgr QaA.
Import Qa9 QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml.
Import QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp Qli.
Import Qaoc Qani Qaec QGK QKv Qad1 QabT QOt.
Import QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QnD.
Import QBo QUQ Qbf Q7F QamJ QaaM QaO Qag Qcv QaP QbL.
Import Qfw QdF Qc7 Qbl QcG QkH Qai QbG Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR Qlh Qh3 Qi5 Qda QiE QhT QlS.
Import Qlx QlU Qhg QjT Qls QlW QlX Qlw Qdp.
Import QmB Qnd Qud Qbs Qlm QtH Qq8 Qgt Q7T QnP Q5m.
Import Qapy QaqI QI7 QzT Qkr QiG Qqq QIJ QNn QSp QSB QO7.
Import Qde Qe4 QarI QaW QcN QPj QRU QRf QS5 QUT Qao6.
Import QOX QNq Qmo QfI Qfo Qei Qax QagD Qao Qch QDf QLZ.
Import QaZ QbB QarK Qasg Qab Qr1 QXW Qew QxM.
Import QbU Qbw ProtectedGlobal Qd3 Q94 Qam QcQ QadL Qag8 Q0O.
Import Qaad QafY Qo2 Qapl Q75 Qaqh QbD QpL QqR Qa8 Ql8.
Import Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ QBH QbF Qft.
Import Qkp QnN QnS Qac1 QiW QhO Qalt QdS Qakc Qagu QXM QXj.
Import Q3S QaQY QdR QaT.
Import QkP Qaw Qbb QhD QaQl QaRJ QeB QaRA Qeb Qaym.
Import QLU Qbm Qbx QwO QbM Qbn QjS Qk2 Qfv QaOB QaJK Q3n.
Import Qdr QapV Qazj QM0 QaHT Q21 QaDm Qvd Qbi QaQ1 QzP.
Import QaJI QaJJ QaII QaNS QKs Q9o QaC2 QasJ QKy QaHV QaDK Qsz.
Import QaCc Qjc QV0 QeS QmZ QhP QbP Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2.
Import QeK QdQ Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qnm Qlt Qjl Qoo Qog Qna QoO QoN QpC QoP QoV.
Import Qoe QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR.
Import Qk0 QiB QaN QcA Qcu Qf9 QfE Qrv Qpw Qn3 Qp3 QMi.
Import QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv QxU QBB QCl.
Import QBU QlA Qct Qb0 Qg1 QRB Qiz QSS QiZ QJW Q51 QsL.
Import Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK QdV QfT QcT QpO Qpn QkX.
Import QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev Qd4.
Import QcF Q34 Q4Y QGp Q4r QjW Q0c Q5b Qaat Qjb QbW.
Import Qcb Qi4 Q9b QfV Qfh QgL Qgu Qby Qba Qbk Qfz Qfj.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz Qef QdD Qdo.
Import Qc8 Qfl Qez Qe8 QfH QfK Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe.
Import Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qg3 Qf5 QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qaz Qfd Qe3.
Import Qb4 Qfy QaD QcV Qhy Qb5 QbX QfS Qcq Qii Qjx Qdw.
Import QfN QfW Qcs Qjk QgJ QcP QaKz Qamo QXN Qip QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT QhQ QbK Qs1.
Import QabY QOY QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 QaPM QaPN.
Import QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm QgF QcL.
Import QjZ Qas7 Qiq QQh Ql7 QA4 QFT QagF Qaw1 Qqh Qazk.
Import QanY QajU QaUv QaWN QcX QaQ3 QaMS QaMJ QyO Qs8 QnT.
Import Qoj QJM QJD Qou QvJ QKk QKa Q7Q Qcz QaKc Qcn QaKw.
Import Qbg Qmd Q6N QatJ QtX QN9 QaAi Qaqr QaE0 QamW QaLf QaPR.
Import QaO9 QaOC QpJ QaPS Qafv QaYI QaPT QaC3.
Import QFq Qas QaPa.
Import QaZ0 Qox Qsw Qa1 QaK Qca Qbj.
Import QacD Qc1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Y9c {F}(lo floor:word 64)(s t:state 64 F):=
forall a:word 64,w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a.

Lemma Yg7U {F} lo floor(s u t:state 64 F):Y9c lo floor s u ->Y9c lo floor u t ->Y9c lo floor s t.
Proof. intros A B a L R;rewrite(B a L R);exact(A a L R). Qed.



 







 
Example system_keeps_builder_globals:
forallb(Qah.entry_ok(Yae true)YgW)(functions guestAst)=true /\
keeps_key(Yae true)YgW(Yh guestFn_process_unchecked_system_transaction)=true /\
keeps_key(strlit "bal_accounts")YgW(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma Ya0J {F}(first u:state 64 F)p:
code first=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)first p u ->
FLOOKUP(globals u)(Yae true)=FLOOKUP(globals first)(Yae true) /\
FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals first)(strlit "bal_accounts").
Proof.
intros C At;destruct system_keeps_builder_globals as(E & KI & KA);destruct accounts_key_preserved as(EA & _).
split;[exact(proj2(Yam _ _ E _ _ _ _ C KI At))|exact(proj2(Yam _ _ EA _ _ _ _ C KA At))].
Qed.
End QB8.

Module QFw.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi.
Import Qbc QbN Q5e QcE Qf2 QaY Q3T QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QrJ QfB QDS QrA QakP QTJ QTU.
Import QT4 QUC Qals Qar Qcd QlE QrC Q4D QF6 QXu Qjo QkQ.
Import QeE Qs5 Qe0 Qh6 Qa4 Qbd Qea Qmx QFL QgP Qja QaI.
Import Qc9 Qds QQ QQq Qti QwR QakA Q23 Qala QaiQ QbI Qco.
Import QfL Qe2 Qdk Qo0 QkA QfJ QBA QcD QakQ QajT QbT QJ.
Import Qaf QbJ QG Qac Qg0 QiA Qzl QYj Qim.
Import Qat Qfe QgM QUh QFe QWF QXE QakB QNM Qmy.
Import QhU QdK QaS Qoi Q6e Qay QaH QuL Qme Qfi.
Import Qb6 QmE Qgn QgV QaC QmG Qa7 Qap Qdl Qik Qk9 Qgk.
Import QkN Qid QlN QsR QuM Qd0 QnO QwW QHY QLC Qa0 Qex.
Import Q7t QajA QwH Qki Q2i QagC Q2w Qjd Qk3 Q0N Qak1.
Import QxH Qdx QnG Qfu Qah6 QZa Qvx Q1D QHa Q1g QiL Q27.
Import QIC Q2V Q4p Q4q Q5B QJ1 Q1h QlD QYM QYB.
Import Qaas Qmi QkU Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5.
Import QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz.
Import Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF.
Import QMs QsO QmM QPv QOV QPI Qtc QPJ QxJ QJ0 Qf4.
Import QeQ QNv QPp QP0 Qra QPK QQz QaG QQo Qgr QaA.
Import Qa9 QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml.
Import QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp Qli.
Import Qaoc Qani Qaec QGK QKv Qad1 QabT QOt.
Import QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QnD.
Import QBo QUQ Qbf Q7F QamJ QaaM QaO Qag Qcv QaP QbL.
Import Qfw QdF Qc7 Qbl QcG QkH Qai QbG Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR Qlh Qh3 Qi5 Qda QiE QhT QlS.
Import Qlx QlU Qhg QjT Qls QlW QlX Qlw Qdp.
Import QmB Qnd Qud Qbs Qlm QtH Qq8 Qgt Q7T QnP Q5m.
Import Qapy QaqI QI7 QzT Qkr QiG Qqq QIJ QNn QSp QSB QO7.
Import Qde Qe4 QarI QaW QcN QPj QRU QRf QS5 QUT Qao6.
Import QOX QNq Qmo QfI Qfo Qei Qax QagD Qao Qch QDf QLZ.
Import QaZ QbB QarK Qasg Qab Qr1 QXW Qew QxM.
Import QbU Qbw ProtectedGlobal Qd3 Q94 Qam QcQ QadL Qag8 Q0O.
Import Qaad QafY Qo2 Qapl Q75 Qaqh QbD QpL QqR Qa8 Ql8.
Import Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ QBH QbF Qft.
Import Qkp QnN QnS Qac1 QiW QhO Qalt QdS Qakc Qagu QXM QXj.
Import Q3S QaQY QdR QaT.
Import QkP Qaw Qbb QhD QaQl QaRJ QeB QaRA Qeb Qaym.
Import QLU Qbm Qbx QwO QbM Qbn QjS Qk2 Qfv QaOB QaJK Q3n.
Import Qdr QapV Qazj QM0 QaHT Q21 QaDm Qvd Qbi QaQ1 QzP.
Import QaJI QaJJ QaII QaNS QKs Q9o QaC2 QasJ QKy QaHV QaDK Qsz.
Import QaCc Qjc QV0 QeS QmZ QhP QbP Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2.
Import QeK QdQ Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qnm Qlt Qjl Qoo Qog Qna QoO QoN QpC QoP QoV.
Import Qoe QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR.
Import Qk0 QiB QaN QcA Qcu Qf9 QfE Qrv Qpw Qn3 Qp3 QMi.
Import QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv QxU QBB QCl.
Import QBU QlA Qct Qb0 Qg1 QRB Qiz QSS QiZ QJW Q51 QsL.
Import Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK QdV QfT QcT QpO Qpn QkX.
Import QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev Qd4.
Import QcF Q34 Q4Y QGp Q4r QjW Q0c Q5b Qaat Qjb QbW.
Import Qcb Qi4 Q9b QfV Qfh QgL Qgu Qby Qba Qbk Qfz Qfj.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz Qef QdD Qdo.
Import Qc8 Qfl Qez Qe8 QfH QfK Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe.
Import Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qg3 Qf5 QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qaz Qfd Qe3.
Import Qb4 Qfy QaD QcV Qhy Qb5 QbX QfS Qcq Qii Qjx Qdw.
Import QfN QfW Qcs Qjk QgJ QcP QaKz Qamo QXN Qip QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT QhQ QbK Qs1.
Import QabY QOY QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 QaPM QaPN.
Import QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm QgF QcL.
Import QjZ Qas7 Qiq QQh Ql7 QA4 QFT QagF Qaw1 Qqh Qazk.
Import QanY QajU QaUv QaWN QcX QaQ3 QaMS QaMJ QyO Qs8 QnT.
Import Qoj QJM QJD Qou QvJ QKk QKa Q7Q Qcz QaKc Qcn QaKw.
Import Qbg Qmd Q6N QatJ QtX QN9 QaAi Qaqr QaE0 QamW QaLf QaPR.
Import QaO9 QaOC QpJ QaPS Qafv QaYI QaPT QaC3.
Import QFq Qas QaPa.
Import QaZ0 Qox Qsw Qa1 QaK Qca Qbj.
Import QacD Qc1.

Import option.

Import QB8 QnH Qdt Qp0 Qxv QmR QXz QqF Qwi Qwm QkY Qmq.
Import QZn Qzp QzV QaBQ QaUW QbmD Qbs9 QaOr Qa2E Qbby Qcl Qeh.
Import QcR QhL QhG QfD QmU Qbh Qne QpF QpQ Qnc Qi3 Qbjg.
Import QKr Qwl QamH QanR QKC Qyj Qacb Qacc Q7A QoF Q6m.
Import QWV QhJ Qabb Qaea Q0w QaaJ Q9L Q52 Qm6 QaeE QadN Qafq.
Import QaU0 QboB QabU QacU QvB QzE Qq3 Qpq QFQ Qf1 Qaoo.
Import Qabe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YlnX {F}(s t:state 64 F)e v key off base r:
mapped s ->YyK key e=Some off ->Ya s key base ->w2n base+off<dimword 64 ->
evaluate(Store e v,s)=(r,t) ->
locals t=locals s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s /\
forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
intros M Addr K Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YamU _ _ _ _ _ Addr K)in E.
destruct(eval s v);[|injection E as _ <-;auto 8].
cbn[ValWord]in E;rewrite(proj2 M)in E;destruct(mem_stores _ _ _ _)as[m|]eqn:W;[|injection E as _ <-;auto 8].
injection E as _ <-;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]]].
assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite Yq by lia;lia).
exact(stores_above _ _ _ _ _ B W).
Qed.

Definition YaKT:=match Yh guestFn_process_unchecked_system_transaction with
|Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.



Definition YbZk p:=YjK[]p=true /\YhO p=true /\excludes_site YlV Yl9 p=true.
Example te_new_floor:YbZk(Yh guestFn_te_new).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example msg_new_floor:YbZk(Yh guestFn_msg_new).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example htab_new_floor:YbZk(Yh guestFn_htab_new).
Proof. vm_compute;repeat split;reflexivity. Qed.

Section Walk.
Context {F:Type}(x:state 64 F)(lo floor:word 64).
Hypothesis Lo88:88<=w2n lo.

Definition YEV(st:state 64 F):=mapped st /\be st=be x /\Y9c lo floor x st /\YaG(w2n floor)(globals st).

Lemma Yjim st u e v key off base r:
YEV st ->YyK key e=Some off ->Ya st key base ->w2n floor<=w2n base ->w2n base+off<dimword 64 ->
evaluate(Store e v,st)=(r,u) ->YEV u /\locals u=locals st.
Proof.
intros(M & B & Sl & H)Addr K Fl Room Run.
destruct(YlnX st u e v key off base r M Addr K Room Run)as(L & G & D & Be & C & Keep).
split;[|exact L].
split;[split;[rewrite C;exact(proj1 M)|rewrite D;exact(proj2 M)]|split;[rewrite Be;exact B|split;[|rewrite G;exact H]]].
intros a A1 A2;rewrite Keep by lia;exact(Sl a A1 A2).
Qed.

 
Lemma Yjik st body ls mid ret:
YEV st ->List.In body[Yh guestFn_te_new;Yh guestFn_msg_new;Yh guestFn_htab_new] ->
evaluate(body,set_locals ls(dec_clock st))=(Some(panSem.Return ret),mid) ->
YEV mid /\(List.In body[Yh guestFn_te_new;Yh guestFn_msg_new] ->exists m,ret=ValWord m /\w2n floor<=w2n m /\w2n m<=w2n Yy).
Proof.
intros(M & B & Sl & (h & Hh & Lo & Hi))In Run.
set(en:=set_locals ls(dec_clock st))in *.
assert(Ce:code en=Yi)by exact(proj1 M).
assert(Floor:YaG(w2n floor)(globals mid)).
{ assert(Chk:YbZk body)by(destruct In as[<-|[<-|[<-|[]]]];[exact te_new_floor|exact msg_new_floor|exact htab_new_floor]).
destruct Chk as(A1 & A2 & A3).
exact(Yhk _ en mid _ ret Ce A1 A2 A3(ex_intro _ h(conj Hh(conj Lo Hi)))Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Cm:code mid=Yi)by exact(proj1(YP _ _ _ _ Run M)).
assert(Below:forall a,w2n a+8<=w2n h ->memory mid a=memory en a).
{ pose proof(w2n_lt Yy)as HL;change(w2n Yy)with 2952790016 in Hi.
destruct In as[<-|[<-|[<-|[]]]].
- destruct(new_environment_heap_prefix en mid ret Ce Run)as(m & Hm & _ & K).
unfold Yo in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-.
apply K;change(dimword 64)with 18446744073709551616;lia.
- destruct(Ya6y en mid ret Ce Run)as(m & Hm & _ & K).
unfold Yo in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-.
apply K;change(dimword 64)with 18446744073709551616;lia.
- exact(Yafw en mid h ret M Hh ltac:(change(w2n Yy)with 2952790016;lia)Run). }
split.
- split;[exact(YP _ _ _ _ Run M)|split;[rewrite Be;exact B|split;[|exact Floor]]].
intros a A1 A2;rewrite(Below a ltac:(lia));exact(Sl a A1 A2).
- intros Two;clear In.
destruct Two as[<-|[<-|[]]].
+ destruct(new_environment_heap_prefix en mid ret Ce Run)as(m & Hm & -> & _);exists m;split;[reflexivity|].
unfold Yo in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-;exact(conj Lo Hi).
+ destruct(Ya6y en mid ret Ce Run)as(m & Hm & -> & _);exists m;split;[reflexivity|].
unfold Yo in Hm;change(FLOOKUP(globals st)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hh in Hm;injection Hm as <-;exact(conj Lo Hi).
Qed.
End Walk.

Ltac Yegp st u Lu:=
repeat match goal with H:Ya st ?k ?b |- _ =>
let H':=fresh "W" in assert(H':Ya u k b)by(unfold Ya in *;rewrite Lu;exact H);clear H end.
Ltac carry_bind st pre key:=
repeat match goal with H:Ya st ?k ?b |- _ =>
let H':=fresh "W" in
assert(H':Ya pre k b)by(unfold pre,Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[Bad|_];[discriminate Bad|exact H]);clear H end.

Ltac setup_step x lo floor Lo88:=
lazymatch goal with
| Run:evaluate(Seq(Store(Op asm.Add[Var Local ?k;panLang.Const ?w])?v)?q,?st)=_,At:reached _ _ _ ?st,I:YEV x lo floor ?st |- _=>
let u:=fresh "u" in let S:=fresh "S" in let T:=fresh "T" in let Iu:=fresh "I" in let Lu:=fresh "Lu" in
destruct(YaB(Store(Op asm.Add[Var Local k;panLang.Const w])v)q st _ _ eq_refl Run)as(u & S & T);
lazymatch goal with K:Ya st k ?base,B:w2n floor<=w2n ?base /\w2n ?base<=w2n Yy |- _=>
destruct(Yjim x lo floor Lo88 st u(Op asm.Add[Var Local k;panLang.Const w])v k(w2n w)base None I eq_refl K(proj1 B)
ltac:(pose proof(proj2 B);change(w2n Yy)with 2952790016 in *;rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia)S)as(Iu & Lu)end;
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ S))as At';
Yegp st u Lu;clear I At Run S;rename Iu into I;rename At' into At;rename T into Run
| Run:evaluate(Seq panLang.Skip ?q,?st)=_,At:reached _ _ _ ?st |- _=>
let u:=fresh "u" in let S:=fresh "S" in let T:=fresh "T" in
destruct(YaB panLang.Skip q st _ _ eq_refl Run)as(u & S & T);
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ S))as At';
rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as <-;
clear At Run;rename At' into At;rename T into Run
| Run:evaluate(DecCall ?k _ ?f _ ?q,?st)=_,At:reached _ _ _ ?st,I:YEV x lo floor ?st,Fy:Yl _=Yl _ |- _=>
lazymatch f with strlit "process_message_call"=>fail | _=>idtac end;
let vs:=fresh "vs" in let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in
let mid:=fresh "mid" in let last:=fresh "last" in
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl);
rewrite(proj1(proj1 I))in Look;
first[lookup_merge_table_body Look(Yh guestFn_te_new)|lookup_merge_table_body Look(Yh guestFn_msg_new)|
lookup_merge_table_body Look(Yh guestFn_htab_new)];
let bd:=lazymatch type of Get with evaluate(?bd,_)=_=>bd end in
assert(InB:List.In bd[Yh guestFn_te_new;Yh guestFn_msg_new;Yh guestFn_htab_new])by(cbn[List.In];first[left;reflexivity|right;left;reflexivity|right;right;left;reflexivity]);
destruct(Yjik x lo floor Lo88 st bd ls mid v I InB Get)as(Imid & Res);clear InB;
let pre:=fresh "pre" in
lazymatch type of Tail with evaluate(_,?pre0)=_=>set(pre:=pre0)in * end;
assert(Ipre:YEV x lo floor pre)by exact Imid;
carry_bind st pre k;
first[let mm:=fresh "mm" in destruct(Res ltac:(cbn[List.In];first[left;reflexivity|right;left;reflexivity|right;right;left;reflexivity]))as(mm & -> & Fl & Hl);
let Kn:=fresh "W" in assert(Kn:Ya pre k mm)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity]);
let Bn:=fresh "B" in assert(Bn:w2n floor<=w2n mm /\w2n mm<=w2n Yy)by exact(conj Fl Hl);clear Fl Hl|idtac];
pose proof(eq_trans Fy Exit)as Fy';
clear I Imid Res At Run Fy Exit Get Enter Look Args Cl;repeat match goal with H:FLOOKUP Yi _=Some _ |- _=>clear H end;repeat match goal with p:list(decname*shape) |- _=>clear p end;repeat match goal with h:shape |- _=>clear h end;rename Ipre into I;rename Post into At;rename Tail into Run;rename Fy' into Fy
end.
 
Theorem Ylae {F}(x y:state 64 F)lo floor rv:
88<=w2n lo ->YEV x lo floor x ->
evaluate(YaKT,x)=(Some(panSem.Return rv),y) ->
exists c q z,q=Yat7 /\reached YaKT x q c /\YEV x lo floor c /\
evaluate(q,c)=(Some(panSem.Return rv),z) /\Yl y=Yl z.
Proof.
intros Lo88 I Run.
pose proof(reached_root YaKT x)as At.
assert(Fy:Yl y=Yl y)by reflexivity.
unfold YaKT in At,Run;cbn[Yh guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:YEV x lo floor ?c,Fy:Yl y=Yl ?zz |- _=>
exists c,q,zz;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|exact Fy]]]]end.
Qed.
End QFw.

Module Qal9.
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
Import Qab QafZ QaO QaT QdR Qcq Qav.
Definition fresh_tx_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition fresh_tx_site(p:prog 64):=match p with panLang.Call _ f[]=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example fresh_tx_writers_exclusion:forallb(YaE fresh_tx_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fresh_tx_init_exclusion:forallb(YaE fresh_tx_site Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_tx_site_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
fresh_tx_site p=true ->reached QG.entry_call s p u ->Yf4 u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT fresh_tx_site Yjl fresh_tx_init_exclusion Yf2(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
assert(InitRange:Yf4 a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YWD YpC a 0)by
(apply(Yal0 YpC a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YakR YpC a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Yarf YpC a 0 C B Rel fresh_tx_site fresh_tx_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.

Theorem YiSI {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start fresh_tx_call s ->
evaluate(fresh_tx_call,s)=(None,t) ->
exists base stop,Yo s base /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
Yo t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n Yy /\
records_in_order t base(Yaa base(n2w 72))stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(fresh_tx_site_heap start s fresh_tx_call M B eq_refl Site)as(base & Ptr & Low & Fit & Al).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some[]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(YcSU st u base v Ms Ptr(conj Low Fit)Exec)as(Ts & stop & H & A & R & Rows)end.
exists base,stop;split;[exact Ptr|split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]]].
exact(YbNz u(set_locals(locals s)u)_ _ _ _ eq_refl Rows).
Qed.
End Qal9.

Module QGg.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi.
Import Qbc QbN Q5e QcE Qf2 QaY Q3T QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QrJ QfB QDS QrA QakP QTJ QTU.
Import QT4 QUC Qals Qar Qcd QlE QrC Q4D QF6 QXu Qjo QkQ.
Import QeE Qs5 Qe0 Qh6 Qa4 Qbd Qea Qmx QFL QgP Qja QaI.
Import Qc9 Qds QQ QQq Qti QwR QakA Q23 Qala QaiQ QbI Qco.
Import QfL Qe2 Qdk Qo0 QkA QfJ QBA QcD QakQ QajT QbT QJ.
Import Qaf QbJ QG Qac Qg0 QiA Qzl QYj Qim.
Import Qat Qfe QgM QUh QFe QWF QXE QakB QNM Qmy.
Import QhU QdK QaS Qoi Q6e Qay QaH QuL Qme Qfi.
Import Qb6 QmE Qgn QgV QaC QmG Qa7 Qap Qdl Qik Qk9 Qgk.
Import QkN Qid QlN QsR QuM Qd0 QnO QwW QHY QLC Qa0 Qex.
Import Q7t QajA QwH Qki Q2i QagC Q2w Qjd Qk3 Q0N Qak1.
Import QxH Qdx QnG Qfu Qah6 QZa Qvx Q1D QHa Q1g QiL Q27.
Import QIC Q2V Q4p Q4q Q5B QJ1 Q1h QlD QYM QYB.
Import Qaas Qmi QkU Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5.
Import QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz.
Import Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF.
Import QMs QsO QmM QPv QOV QPI Qtc QPJ QxJ QJ0 Qf4.
Import QeQ QNv QPp QP0 Qra QPK QQz QaG QQo Qgr QaA.
Import Qa9 QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml.
Import QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp Qli.
Import Qaoc Qani Qaec QGK QKv Qad1 QabT QOt.
Import QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QnD.
Import QBo QUQ Qbf Q7F QamJ QaaM QaO Qag Qcv QaP QbL.
Import Qfw QdF Qc7 Qbl QcG QkH Qai QbG Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR Qlh Qh3 Qi5 Qda QiE QhT QlS.
Import Qlx QlU Qhg QjT Qls QlW QlX Qlw Qdp.
Import QmB Qnd Qud Qbs Qlm QtH Qq8 Qgt Q7T QnP Q5m.
Import Qapy QaqI QI7 QzT Qkr QiG Qqq QIJ QNn QSp QSB QO7.
Import Qde Qe4 QarI QaW QcN QPj QRU QRf QS5 QUT Qao6.
Import QOX QNq Qmo QfI Qfo Qei Qax QagD Qao Qch QDf QLZ.
Import QaZ QbB QarK Qasg Qab Qr1 QXW Qew QxM.
Import QbU Qbw ProtectedGlobal Qd3 Q94 Qam QcQ QadL Qag8 Q0O.
Import Qaad QafY Qo2 Qapl Q75 Qaqh QbD QpL QqR Qa8 Ql8.
Import Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ QBH QbF Qft.
Import Qkp QnN QnS Qac1 QiW QhO Qalt QdS Qakc Qagu QXM QXj.
Import Q3S QaQY QdR QaT.
Import QkP Qaw Qbb QhD QaQl QaRJ QeB QaRA Qeb Qaym.
Import QLU Qbm Qbx QwO QbM Qbn QjS Qk2 Qfv QaOB QaJK Q3n.
Import Qdr QapV Qazj QM0 QaHT Q21 QaDm Qvd Qbi QaQ1 QzP.
Import QaJI QaJJ QaII QaNS QKs Q9o QaC2 QasJ QKy QaHV QaDK Qsz.
Import QaCc Qjc QV0 QeS QmZ QhP QbP Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2.
Import QeK QdQ Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qnm Qlt Qjl Qoo Qog Qna QoO QoN QpC QoP QoV.
Import Qoe QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR.
Import Qk0 QiB QaN QcA Qcu Qf9 QfE Qrv Qpw Qn3 Qp3 QMi.
Import QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv QxU QBB QCl.
Import QBU QlA Qct Qb0 Qg1 QRB Qiz QSS QiZ QJW Q51 QsL.
Import Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK QdV QfT QcT QpO Qpn QkX.
Import QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev Qd4.
Import QcF Q34 Q4Y QGp Q4r QjW Q0c Q5b Qaat Qjb QbW.
Import Qcb Qi4 Q9b QfV Qfh QgL Qgu Qby Qba Qbk Qfz Qfj.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz Qef QdD Qdo.
Import Qc8 Qfl Qez Qe8 QfH QfK Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe.
Import Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qg3 Qf5 QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qaz Qfd Qe3.
Import Qb4 Qfy QaD QcV Qhy Qb5 QbX QfS Qcq Qii Qjx Qdw.
Import QfN QfW Qcs Qjk QgJ QcP QaKz Qamo QXN Qip QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT QhQ QbK Qs1.
Import QabY QOY QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 QaPM QaPN.
Import QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm QgF QcL.
Import QjZ Qas7 Qiq QQh Ql7 QA4 QFT QagF Qaw1 Qqh Qazk.
Import QanY QajU QaUv QaWN QcX QaQ3 QaMS QaMJ QyO Qs8 QnT.
Import Qoj QJM QJD Qou QvJ QKk QKa Q7Q Qcz QaKc Qcn QaKw.
Import Qbg Qmd Q6N QatJ QtX QN9 QaAi Qaqr QaE0 QamW QaLf QaPR.
Import QaO9 QaOC QpJ QaPS Qafv QaYI QaPT QaC3.
Import QFq Qas QaPa.
Import QaZ0 Qox Qsw Qa1 QaK Qca Qbj.
Import QacD Qc1.

Import option.

Import QB8 QnH Qdt Qp0 Qxv QmR QXz QqF Qwi Qwm QkY Qmq.
Import QZn Qzp QzV QaBQ QaUW QbmD Qbs9 QaOr Qa2E Qbby Qcl Qeh.
Import QcR QhL QhG QfD QmU Qbh Qne QpF QpQ Qnc Qi3 Qbjg.
Import QKr Qwl QamH QanR QKC Qyj Qacb Qacc Q7A QoF Q6m.
Import QWV QhJ Qabb Qaea Q0w QaaJ Q9L Q52 Qm6 QaeE QadN Qafq.
Import QaU0 QboB QabU QacU QvB QzE Qq3 Qpq QFQ Qf1 Qaoo.
Import Qabe.
Import QFw QafZ Qal9.
Import QQk Qahl QaiA QahR Qui Qbk6 Qbk7 QjX.
Import QI9 QWI Qbe Qgh QLH Q5C QPd QBy Qth.
Import Q1r Qf8 Q4A QA0 QC0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YiRN {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
YEJ s bs pl rows n bo arr ->
exists builder buf tx log,initialized_builder_tables s builder buf Yvp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\w2n arr+128<=w2n builder /\w2n buf+64<=w2n tx /\
YaV t bs pl rows n bo arr tx log(BuilderArena builder).
Proof.
intros M Base At Prior Saved Cut Run B0 Bs(hp & log & builder & buf & old & H & J & Buf & Builders & ArrBuilder & Space & Bind & Group & Unique & Bounds).
destruct(YtK start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & (Bg & Dom & Byte & Cells)).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YMe start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YaJQ t hp stop tx_rows(Yaa hp(n2w 72))ltac:(lia)tx_row_compatible Tables)
as(fresh & Slots & Layout).
exists builder,buf,hp,log;split;[exact Builders|split;[exact Buf|split;[exact ArrBuilder|split;[exact Space|]]]].
exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[rewrite Bg;exact Bs|split;[exact T|]]]]]]].
split;[apply(Ybn8 s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bind)|split;[exact Slots|]].
split;[exact(Ydc0 s t hp stop _ old fresh Group Unique ltac:(lia)Layout)|].
split.
- apply(YbYM s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
- intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.

 
Theorem YiVM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(lo floor:word 64):
let key:=YE bs in
mapped s ->YaV s bs pl rows n bo arr tx log(BuilderArena builder) ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->
w2n key+64<=w2n builder ->w2n builder<=w2n lo ->w2n floor<=w2n tx ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Y9c lo floor s t.
Proof.
intros key M G K KLo KHi KB BL FT Run a A1 A2;subst key.
apply(Ydgv s t bs pl rows n bo arr tx log(BuilderArena builder)ret a M G K KLo KHi Run builder(w2n tx-w2n builder)).
- unfold Ybp;right;right;right;right;left;split;reflexivity.
- unfold YA;lia.
- right;lia.
Qed.
End QGg.

Module QFH.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi.
Import Qbc QbN Q5e QcE Qf2 QaY Q3T QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QrJ QfB QDS QrA QakP QTJ QTU.
Import QT4 QUC Qals Qar Qcd QlE QrC Q4D QF6 QXu Qjo QkQ.
Import QeE Qs5 Qe0 Qh6 Qa4 Qbd Qea Qmx QFL QgP Qja QaI.
Import Qc9 Qds QQ QQq Qti QwR QakA Q23 Qala QaiQ QbI Qco.
Import QfL Qe2 Qdk Qo0 QkA QfJ QBA QcD QakQ QajT QbT QJ.
Import Qaf QbJ QG Qac Qg0 QiA Qzl QYj Qim.
Import Qat Qfe QgM QUh QFe QWF QXE QakB QNM Qmy.
Import QhU QdK QaS Qoi Q6e Qay QaH QuL Qme Qfi.
Import Qb6 QmE Qgn QgV QaC QmG Qa7 Qap Qdl Qik Qk9 Qgk.
Import QkN Qid QlN QsR QuM Qd0 QnO QwW QHY QLC Qa0 Qex.
Import Q7t QajA QwH Qki Q2i QagC Q2w Qjd Qk3 Q0N Qak1.
Import QxH Qdx QnG Qfu Qah6 QZa Qvx Q1D QHa Q1g QiL Q27.
Import QIC Q2V Q4p Q4q Q5B QJ1 Q1h QlD QYM QYB.
Import Qaas Qmi QkU Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5.
Import QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz.
Import Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF.
Import QMs QsO QmM QPv QOV QPI Qtc QPJ QxJ QJ0 Qf4.
Import QeQ QNv QPp QP0 Qra QPK QQz QaG QQo Qgr QaA.
Import Qa9 QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml.
Import QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp Qli.
Import Qaoc Qani Qaec QGK QKv Qad1 QabT QOt.
Import QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QnD.
Import QBo QUQ Qbf Q7F QamJ QaaM QaO Qag Qcv QaP QbL.
Import Qfw QdF Qc7 Qbl QcG QkH Qai QbG Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR Qlh Qh3 Qi5 Qda QiE QhT QlS.
Import Qlx QlU Qhg QjT Qls QlW QlX Qlw Qdp.
Import QmB Qnd Qud Qbs Qlm QtH Qq8 Qgt Q7T QnP Q5m.
Import Qapy QaqI QI7 QzT Qkr QiG Qqq QIJ QNn QSp QSB QO7.
Import Qde Qe4 QarI QaW QcN QPj QRU QRf QS5 QUT Qao6.
Import QOX QNq Qmo QfI Qfo Qei Qax QagD Qao Qch QDf QLZ.
Import QaZ QbB QarK Qasg Qab Qr1 QXW Qew QxM.
Import QbU Qbw ProtectedGlobal Qd3 Q94 Qam QcQ QadL Qag8 Q0O.
Import Qaad QafY Qo2 Qapl Q75 Qaqh QbD QpL QqR Qa8 Ql8.
Import Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ QBH QbF Qft.
Import Qkp QnN QnS Qac1 QiW QhO Qalt QdS Qakc Qagu QXM QXj.
Import Q3S QaQY QdR QaT.
Import QkP Qaw Qbb QhD QaQl QaRJ QeB QaRA Qeb Qaym.
Import QLU Qbm Qbx QwO QbM Qbn QjS Qk2 Qfv QaOB QaJK Q3n.
Import Qdr QapV Qazj QM0 QaHT Q21 QaDm Qvd Qbi QaQ1 QzP.
Import QaJI QaJJ QaII QaNS QKs Q9o QaC2 QasJ QKy QaHV QaDK Qsz.
Import QaCc Qjc QV0 QeS QmZ QhP QbP Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2.
Import QeK QdQ Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qnm Qlt Qjl Qoo Qog Qna QoO QoN QpC QoP QoV.
Import Qoe QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR.
Import Qk0 QiB QaN QcA Qcu Qf9 QfE Qrv Qpw Qn3 Qp3 QMi.
Import QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv QxU QBB QCl.
Import QBU QlA Qct Qb0 Qg1 QRB Qiz QSS QiZ QJW Q51 QsL.
Import Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK QdV QfT QcT QpO Qpn QkX.
Import QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev Qd4.
Import QcF Q34 Q4Y QGp Q4r QjW Q0c Q5b Qaat Qjb QbW.
Import Qcb Qi4 Q9b QfV Qfh QgL Qgu Qby Qba Qbk Qfz Qfj.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz Qef QdD Qdo.
Import Qc8 Qfl Qez Qe8 QfH QfK Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe.
Import Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qg3 Qf5 QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qaz Qfd Qe3.
Import Qb4 Qfy QaD QcV Qhy Qb5 QbX QfS Qcq Qii Qjx Qdw.
Import QfN QfW Qcs Qjk QgJ QcP QaKz Qamo QXN Qip QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT QhQ QbK Qs1.
Import QabY QOY QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 QaPM QaPN.
Import QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm QgF QcL.
Import QjZ Qas7 Qiq QQh Ql7 QA4 QFT QagF Qaw1 Qqh Qazk.
Import QanY QajU QaUv QaWN QcX QaQ3 QaMS QaMJ QyO Qs8 QnT.
Import Qoj QJM QJD Qou QvJ QKk QKa Q7Q Qcz QaKc Qcn QaKw.
Import Qbg Qmd Q6N QatJ QtX QN9 QaAi Qaqr QaE0 QamW QaLf QaPR.
Import QaO9 QaOC QpJ QaPS Qafv QaYI QaPT QaC3.
Import QFq Qas QaPa.
Import QaZ0 Qox Qsw Qa1 QaK Qca Qbj.
Import QacD Qc1.

Import option.

Import QB8 QnH Qdt Qp0 Qxv QmR QXz QqF Qwi Qwm QkY Qmq.
Import QZn Qzp QzV QaBQ QaUW QbmD Qbs9 QaOr Qa2E Qbby Qcl Qeh.
Import QcR QhL QhG QfD QmU Qbh Qne QpF QpQ Qnc Qi3 Qbjg.
Import QKr Qwl QamH QanR QKC Qyj Qacb Qacc Q7A QoF Q6m.
Import QWV QhJ Qabb Qaea Q0w QaaJ Q9L Q52 Qm6 QaeE QadN Qafq.
Import QaU0 QboB QabU QacU QvB QzE Qq3 Qpq QFQ Qf1 Qaoo.
Import Qabe.
Import QFw QafZ Qal9.
Import QQk Qahl QaiA QahR Qui Qbk6 Qbk7 QjX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Definition Ye8L {F}(root:prog 64)(start base:state 64 F)lo floor(p:prog 64):=
forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->YEV base lo floor s ->YEV base lo floor t.
Definition Ye8K {F}(root:prog 64)(start base:state 64 F)lo floor f:=
forall(vs:list(panSem.v 64))b ls rt e z v,lookup_code Yi f vs=Some(b,(ls,rt)) ->reached root start b e ->
evaluate(b,e)=(Some(panSem.Return v),z) ->YEV base lo floor e ->YEV base lo floor z.

Lemma YbPX {F}(base s t:state 64 F)lo floor:Yl t=Yl s ->YEV base lo floor s ->YEV base lo floor t.
Proof.
intros Fr(M & B & Sl & H);split;[|split;[|split]].
- split;[change(code(Yl t)=Yi);rewrite Fr;exact(proj1 M)|change(memaddrs(Yl t)=ordinaryDomain);rewrite Fr;exact(proj2 M)].
- change(be(Yl t)=be base);rewrite Fr;exact B.
- intros a A1 A2;change(memory(Yl t)a=memory base a);rewrite Fr;exact(Sl a A1 A2).
- change(YaG(w2n floor)(globals(Yl t)));rewrite Fr;exact H.
Qed.
Lemma Yg5R {F}(base mid s:state 64 F)lo floor:YEV base lo floor mid ->YEV mid lo floor s ->YEV base lo floor s.
Proof.
intros(_ & B1 & S1 & _)(M & B2 & S2 & H);split;[exact M|split;[congruence|split;[|exact H]]].
intros a A1 A2;rewrite(S2 a A1 A2);exact(S1 a A1 A2).
Qed.
Lemma Yg5Q {F}(s:state 64 F)lo floor base:YEV base lo floor s ->YEV s lo floor s.
Proof. intros(M & _ & _ & H);split;[exact M|split;[reflexivity|split;[intros a _ _;reflexivity|exact H]]]. Qed.

 



Example fresh_tx_floor:YbZk(Yh guestFn_state_fresh_tx).
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem Yf1U {F}(start first:state 64 F)lower lo floor:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sys_body first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall s,reached sys_body first fresh_tx_call s ->lower<=clock s) ->88<=w2n lo ->
Ye8L sys_body first first lo floor fresh_tx_call.
Proof.
intros M Base Root U P Time Lo88 s t At Run I.
pose proof I as(Ms & B & Sl & (h & Hh & FlH & HiH)).
destruct(YtK start s t lower M Base(Yn _ _ _ _ _ _ Root At)U P(Time s At)Run)
as(base & Hb & _ & (_ & Dom & Be & Older)).
unfold Yo in Hb;rewrite Hh in Hb;injection Hb as <-.
destruct(YcW s t None _ _ Run)as(body & ls & sh & ret & u & Entry & Body & Fr & _).
pose proof Entry as(vs & _ & Look & _).
assert(Decl:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct fresh_tx_floor as(C1 & C2 & C3).
change(evaluate(Yh guestFn_state_fresh_tx,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u))in Body.
pose proof(Yhk(Yh guestFn_state_fresh_tx)(set_locals ls(dec_clock s))u _ ret(proj1 Ms)C1 C2 C3(ex_intro _ h(conj Hh(conj FlH HiH)))Body)as Hu.
split;[|split;[rewrite Be;exact B|split]].
- split;[change(code(Yl t)=Yi);rewrite Fr;exact(proj1(YP _ _ _ _ Body Ms))|rewrite Dom;exact(proj2 Ms)].
- intros a A1 A2;rewrite(Older a ltac:(lia)ltac:(lia));exact(Sl a A1 A2).
- change(YaG(w2n floor)(globals(Yl t)));rewrite Fr;exact Hu.
Qed.
End QFH.

Module QGh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import Ast.
Import SourceSemantics Parameters.
Import QE9 QC0 Qtn Qd2 QgC Qb4 Qba Qbk Qby Qah Qrw QqA Qym Qkb QaU QAp QrB QoD Qe4 QBX Qau QC5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qip Qcp QaW Qac Qbs Qgh QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Import Qbm Qb5 Qbn Qaq.
Import Qii QaT Qbb QaO Qa9.
Import Qbo QAY QuB QB8 QGg.
Import Parameters.
Import SourceSemantics.
Import Base.
Import QBv Qav QY Qar QaI QbT Qa0 QF4 QfV Qfh QZ QgL.
Import Qgu QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS.
Import Qdg QcI ProtectedGlobal Qcg Qax Qfz QbB QbG Qfj Qam Qag Qak.
Import QbH Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO QcS Qef QbI QdR Qda Qbi QcT QdD Qev Qco.
Import Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH.
Import Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5.
Import Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5.
Import Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qfd Qe3 QeB Qeb Qfy QaD Qbx.
Import QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qjk QgJ Qlj Qdj QtX.
Import QbN QF5 Qm8 QFA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

 
Section ArenaAccount.
Context(bs pl rows count bo arr tx log:word64)(builder:builder_region).
Local Definition act {F}(s:state 64 F):=YaV s bs pl rows count bo arr tx log builder.
Local Abbreviation owns:=(Yda(Ybp bs pl rows count log bo arr builder tx)tx).

Lemma YaS1 {F}(s t:state 64 F):Yl t=Yl s ->act s ->act t.
Proof.
intros Fr G;change(YaV(Yl t)bs pl rows count bo arr tx log builder);rewrite Fr;exact G.
Qed.

Theorem YhDo {F}(s t:state 64 F)(block:bool)addr:
mapped s ->act s ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Y44 block,s)=(None,t) ->
act t /\(forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M Group Lo Near Addr Run.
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
assert(Ge:YaV en bs pl rows count bo arr tx log builder)by(exact Group).
assert(De:Yj en base(record_offset row)=Word(Yv r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
assert(Query:forall a,Yct addr(record_key_size row)a ->exists b len,owns b len /\YA b len a).
{ intros a In;rewrite Width in In.
refine(Yxd bs pl rows count log bo arr builder tx addr 20 ltac:(lia)
Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yv r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Yba7 en last bs pl rows count bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Keep).
split;[exact Tables|exact Keep].
Qed.

Theorem YhDl {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,(forall b len a,owns b len ->YA b len a ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->act s ->observe s ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->act en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->act last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->act t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->act x ->observe x ->Ya x(strlit "addr")addr ->
evaluate(Y44 block,x)=(None,y) ->act y /\observe y).
{ intros x y block Map Tables SeenX Addr Mark.
destruct(YhDo x y block addr Map Tables Lo Hi Addr Mark)as(New & Keep).
exact(conj New(Preserve x y Keep SeenX)). }
destruct(YaB(YdR 8 "addr")_ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Ymp opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YP _ _ _ _ Mark M)as Mu.
destruct(Yaw6 _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(YaS1 u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(YaS1 u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Again);exact Key).
pose proof(YP _ _ _ _ Again Mm)as Mz.
destruct(YoL _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(YaS1 z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaB(Y44 true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me(YaS1 z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(Yjk _ _ _ _ Returned))as Before.
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(YaS1 u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(YaS1 last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem YhDh {F}(start s t:state 64 F)addr rv(observe:state 64 F->Prop):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_get_account)s ->
act s ->w2n YF<=w2n bs ->
96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall x y,(forall b len a,owns b len ->YA b len a ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->act en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->act last /\observe last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->act t /\observe t.
Proof.
intros M Base Site W Front Lo Hi A Preserve Seen Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Yvf in Run,Site,Witness.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:clock t<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ Ms Here)).
assert(Wit:forall u last r,reached opt en after_block_read u ->act u ->observe u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),last) ->clock z<=clock last ->act last /\observe last).
{ intros u last r At Au Ou Ev Tm;apply(Witness u last r(Yn _ _ _ _ _ _ Here At)Au Ou Ev);lia. }
destruct(YhDl en z addr v observe Preserve Me(YaS1 s en eq_refl W)(Frames s en eq_refl Seen)Lo Hi eq_refl Wit Get)as(Z & SeenZ).
pose proof(YaS1 z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(YaS1 b t Result B)(Frames b t Result SeenB))].
assert(E:reached QG.entry_call start YfY b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof B as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _ & _ & _ & _ & _ & _ & Range).
destruct(returning_empty_account_heap_frame start b mid hp M Base E Ptr Align High ltac:(lia)Call)as(top & Fr & _).
split.
- apply(YaS1 mid t Result);exact(Y3n b mid bs pl rows count bo arr tx log builder hp top B Fr).
- apply(Frames mid t Result).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros base len a R[Low HighWord];destruct(Range _ _ R)as(Bottom & _ & Ceiling);exact(Keep a ltac:(lia)).
Qed.
End ArenaAccount.

Import Qcm QFw QFH Qjk.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:=(Yh guestFn_ext_code_of).

Example ext_code_floor:YbZk ext_body.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem YhDj input ctxt s0 k first e z lower bs pl rows n bo arr tx log bld addr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body first ->reached sys_body first ext_body e ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV e bs pl rows n bo arr tx log(BuilderArena bld) ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->w2n(YE bs)+64<=w2n bld ->
w2n bld<=w2n lo ->w2n floor<=w2n tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->Ya e(strlit "addr")addr ->
evaluate(ext_body,e)=(Some(panSem.Return rv),z) ->lower<=clock z ->Y9c lo floor e z.
Proof.
intros D start Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Root Site)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
assert(Preserve:forall x y:state 64 HostMemory.HostMemory,
(forall b len a,Yda(Ybp bs pl rows n log bo arr(BuilderArena bld)tx)tx b len ->YA b len a ->memory y a=memory x a) ->
Y9c lo floor e x ->Y9c lo floor e y).
{ intros x y Keep Sx a A1 A2;rewrite(Keep bld(w2n tx-w2n bld)a);[exact(Sx a A1 A2)| |].
- left;unfold Ybp;right;right;right;right;left;split;reflexivity.
- unfold YA;lia. }
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ e)Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval e)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
assert(Wit:forall en fin v,reached(Yh guestFn_get_account)account_entry after_block_read en ->
YaV en bs pl rows n bo arr tx log(BuilderArena bld) ->Y9c lo floor e en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),fin) ->clock mid<=clock fin ->
YaV fin bs pl rows n bo arr tx log(BuilderArena bld) /\Y9c lo floor e fin).
{ intros en fin v At Ge Se Ev Tm.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Account At))as Sys.
destruct(Yac9 input ctxt s0 k first after_block_read en D Root Sys)as(owner & nib & Bq & NibEn & NibFit).
pose proof Ge as(_ & _ & _ & _ & _ & _ & _ & _ & BsG & _);rewrite BsG in Bq;injection Bq as <-.
assert(Startup:FLOOKUP(globals(YcA start))YaD=Some(ValWord nib)).
{ pose proof(YjS input ctxt s0 k first after_block_read en D Root Sys)as O;rewrite NibEn in O;exact(eq_sym O). }
assert(Low:lower<=clock fin)by lia.
split.
- exact(Yazp input ctxt s0 k en fin lower bs pl rows n bo arr tx log(BuilderArena bld)nib v D
(Yn _ _ _ _ _ _ Root Sys)NibEn NibFit U P Ge Front Ev Low).
- pose proof Ge as(hp & _ & _ & Ptr & _ & Limit & _ & TxEnd & _).
intros w A1 A2;rewrite<-(Se w A1 A2).
assert(Old:YX7 start floor w).
{ split;[lia|split;[lia|exists nib;split;[exact Startup|lia]]]. }
assert(Ceil:w2n floor<=w2n hp)by lia.
exact(Yc6G input ctxt s0 k first en fin lower hp floor w v D Root Sys U P Ptr Limit Ceil Old Ev Low). }
destruct(YhDh bs pl rows n bo arr tx log(BuilderArena bld)start account_entry mid addr a(fun x=>Y9c lo floor e x)
M Base(Yn _ _ _ _ _ _ Full Account)G Front Lo Near eq_refl Preserve(fun w _ _=>eq_refl)Wit Get)as(Mid & SeenMid).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yh guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
assert(Mc:mapped code_entry)by(exact(path_mapped _ _ _ _ Ms CodeSite)).
assert(Gc:YaV code_entry bs pl rows n bo arr tx log(BuilderArena bld))
by(exact(YaS1 bs pl rows n bo arr tx log(BuilderArena bld)mid code_entry eq_refl Mid)).
destruct(YmH input ctxt s0 k first _ code_entry D Root(Yn _ _ _ _ _ _ Site CodeSite))as(bs' & Bs' & Sk).
pose proof Gc as(_ & _ & _ & _ & _ & _ & _ & _ & Bc & _).
rewrite Bc in Bs';injection Bs' as <-.
pose proof(YiVM code_entry post bs pl rows n bo arr tx log bld v lo floor Mc Gc Sk KLo KHi KB BL FT CodeRun)as SlabCode.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Final.
intros w A1 A2.
change(memory(Yl z)w=memory e w);rewrite Final.
change(memory post w=memory e w);rewrite(SlabCode w A1 A2).
exact(SeenMid w A1 A2).
Qed.

 
Theorem YhDi input ctxt s0 k first base e z lower bs pl rows n bo arr tx log bld addr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body first ->reached sys_body first ext_body e ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV e bs pl rows n bo arr tx log(BuilderArena bld) ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->w2n(YE bs)+64<=w2n bld ->
w2n bld<=w2n lo ->w2n floor<=w2n tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->Ya e(strlit "addr")addr ->
evaluate(ext_body,e)=(Some(panSem.Return rv),z) ->lower<=clock z ->
YEV base lo floor e ->YEV base lo floor z.
Proof.
intros D start Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time(Me & Be & Sl & Al).
pose proof(YhDj input ctxt s0 k first e z lower bs pl rows n bo arr tx log bld addr rv lo floor
D Root Site U P G Front KLo KHi KB BL FT Lo Near Addr Run Time)as Keep.
destruct ext_code_floor as(C1 & C2 & C3).
split;[exact(YP _ _ _ _ Run Me)|split;[rewrite(evaluated_byte_order _ _ _ _ Run);exact Be|split]].
- exact(Yg7U lo floor base e z Sl Keep).
- exact(Yhk ext_body e z _ rv(proj1 Me)C1 C2 C3 Al Run).
Qed.
End QGh.

Module QFX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import Ast.
Import SourceSemantics Parameters.
Import QGh QGg QB8 QFw QFH Qc1 QeB Qbn QbX Qb5 Qas Qaz Qht Qav Qbs Qac Qaa QG QQ Qe4 Qkb Qai QaW Qgh Qad.
Import Parameters.
Import SourceSemantics.
Import Base.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qba Qbk Qby Qah Qrw.
Import QqA Qym QaU QAp QrB QoD QBX Qau QC5 Qem Qrc QqY.
Import QdU QdJ Qc4 QhA QeU Qx8 QdV QBj Qip QsQ QbR Qaj.
Import Qan Qcs QAn Qnn QaB QN QT Qaf QJ QU Qab Qbm.
Import Qaq Qii QaT Qbb QaO Qa9 Qbo QAY QuB QBv QY Qar.
Import QaI QbT Qa0 QF4 QfV Qfh QZ QgL Qgu QaM Qd8 Qct.
Import QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qcg.
Import Qax Qfz QbB QbG Qfj Qam Qag Qak QbH Qc0 Qfa QfA.
Import Qdb QeA Qbz QaZ Qa8 Qae Qao QbO QcS Qef QbI.
Import QdR Qda Qbi QcT QdD Qev Qco Qd4 Qat Qdo Qc8 QcF.
Import Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm.
Import QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc.
Import QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha Qhb.
Import QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs.
Import Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY.
Import Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej.
Import Qfd Qe3 Qeb Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv.
Import QfS Qcq Qjx QfE Qcu QcA Qdw QfN QfW Qjk QgJ Qlj.
Import Qdj QtX QbN QF5 Qm8 QFA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:=(Yh guestFn_ext_code_of).

Lemma YhRw {F}(s:state 64 F)a b x y:
initialized_builder_tables s a x Yvp ->initialized_builder_tables s b y Yvp ->a=b.
Proof.
cbn[Yvp initialized_builder_tables].
intros(s1 & G1 & _)(s2 & G2 & _);rewrite G1 in G2;injection G2 as E;exact E.
Qed.

 
Definition Yer4 {F}(first:state 64 F)lower lo floor:=
forall m1 vs b ls rt z v,evaluate(fresh_tx_call,first)=(None,m1) ->
extra.OPT_MMAP(eval m1)[Var Local(strlit "target")]=Some vs ->
lookup_code Yi(strlit "ext_code_of")vs=Some(b,(ls,rt)) ->reached sys_body first b(set_locals ls(dec_clock m1)) ->
evaluate(b,set_locals ls(dec_clock m1))=(Some(panSem.Return v),z) ->lower<=clock z ->
YEV first lo floor(set_locals ls(dec_clock m1)) ->YEV first lo floor z.

Theorem YfqU input ctxt s0 k first lower bs pl rows n bo arr target(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock first ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->YEJ first bs pl rows n bo arr ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor Yvp ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
Ya first(strlit "target")target ->96<=w2n target ->w2n target+20<=w2n bs ->
Yer4 first lower lo floor.
Proof.
intros D start Root U P Time Low Bs Init Front KeyEarly Builder BufG Tg TLo THi m1 vs b ls rt z v Fresh Args Look Enter Run Tz I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
assert(AtF:reached sys_body first fresh_tx_call first)by(exact(reached_child _ _ _ _ _ _(reached_root sys_body first)(seq_left_run _ _ _))).
destruct(YiRN start first m1 lower bs pl rows n bo arr M Base(Yn _ _ _ _ _ _ Root AtF)U P Time Fresh Low Bs Init)
as(bld & buf & tx & log & Ib & Kb & ArrB & BufTx & G).
pose proof(YhRw first bld lo buf floor Ib Builder)as ->.
rewrite BufG in Kb;injection Kb as <-.
pose proof I as(Me & _).
destruct(YbI _ _ _ _ _ Fresh Logic.I)as(vs0 & pc0 & ls0 & sh0 & v0 & u0 & _ & _ & _ & _ & Em).
assert(Tm:Ya m1(strlit "target")target)by(unfold Ya;rewrite Em;exact Tg).
change(extra.OPT_MMAP(eval m1)[Var Local(strlit "target")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Tm;rewrite Tm in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(e:=st)in * end.
assert(Ge:YaV e bs pl rows n bo arr tx log(BuilderArena lo))
by(exact(YaS1 bs pl rows n bo arr tx log(BuilderArena lo)m1 e eq_refl G)).
pose proof G as(hp & _ & _ & _ & _ & Limit & BsTx & TxHp & _ & _ & _ & _ & _ & _ & Range).
destruct(Range lo(w2n tx-w2n lo))as(_ & Len & _).
{ left;unfold Ybp;right;right;right;right;left;split;reflexivity. }
assert(KLo:w2n bs+80<=w2n(YE bs))by(apply YlI;lia).
exact(YhDi input ctxt s0 k first first e z lower bs pl rows n bo arr tx log lo target v lo floor
D Root Enter U P Ge Front KLo ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)TLo THi eq_refl Run Tz I).
Qed.

 
Theorem YluB {F}(first fin:state 64 F)lower lo floor rv:
88<=w2n lo ->YEV first lo floor first ->lower<=clock fin ->
Ye8L sys_body first first lo floor fresh_tx_call ->
Yer4 first lower lo floor ->
Ye8K sys_body first first lo floor(strlit "process_message_call") ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
exists before last,reached sys_body first YeX before /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\Yl fin=Yl last /\
YEV first lo floor before.
Proof.
intros Lo88 I0 Cut FreshOk ExtOk MsgOk Run.
pose proof(reached_root sys_body first)as At0.
change(evaluate(Seq fresh_tx_call(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YaKT),first)
=(Some(panSem.Return rv),fin))in Run.
destruct(YaB fresh_tx_call _ first fin rv eq_refl Run)as(m1 & F1 & T1).
pose proof(FreshOk first m1(reached_child _ _ _ _ _ _ At0(seq_left_run _ _ _))F1 I0)as I1.
pose proof(reached_child _ _ _ _ _ _ At0(seq_right_run _ _ _ _ F1))as At1.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At1 T1)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1(proj1 I1))in Look.
assert(Tmid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock mid)in Le;lia. }
pose proof(ExtOk m1 vs b ls rt mid v F1 Args Look Enter Get Tmid(YbPX first m1 _ lo floor eq_refl I1))as I2.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ipre:YEV first lo floor pre)by exact(YbPX first mid pre lo floor eq_refl I2).
destruct(Ylae pre last lo floor rv Lo88(Yg5Q pre lo floor first Ipre)Tail)as(c & q & z & -> & AtQ & Ic & RunQ & Fz).
pose proof(Yg5R first pre c lo floor Ipre Ic)as Ic'.
pose proof(Yn _ _ _ _ _ _ Post AtQ)as AtC.
destruct system_binding_shape as(args & Eb);rewrite Eb in AtC,RunQ.
destruct(YeE _ _ _ _ _ _ _ _ _ _ AtC RunQ)as(vs2 & b2 & ls2 & rt2 & v2 & mid2 & last2 & Args2 & Look2 & Enter2 & Get2 & Post2 & Tail2 & Exit2 & Cl2).
rewrite(proj1(proj1 Ic'))in Look2.
pose proof(MsgOk vs2 b2 ls2 rt2 _ mid2 v2 Look2 Enter2 Get2(YbPX first c _ lo floor eq_refl Ic'))as I3.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Ipre2:YEV first lo floor pre2)by exact(YbPX first mid2 pre2 lo floor eq_refl I3).
rewrite system_tail_shape in Tail2,Post2.
destruct(YaB panLang.Skip YeX pre2 last2 rv eq_refl Tail2)as(u & Sk & T3).
pose proof(reached_child _ _ _ _ _ _ Post2(seq_right_run _ _ _ _ Sk))as AtB.
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as <-.
exists pre2,last2;split;[exact AtB|split;[exact T3|split;[|exact Ipre2]]].
exact(eq_trans Exit(eq_trans Fz Exit2)).
Qed.

Import QuF.

 
Theorem YluA input ctxt s0 k first fin lower bs pl rows n bo arr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->YEJ first bs pl rows n bo arr ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor Yvp ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
88<=w2n lo ->YEV first lo floor first ->
Ye8K sys_body first first lo floor(strlit "process_message_call") ->
exists before last,reached sys_body first YeX before /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\Yl fin=Yl last /\
YEV first lo floor before.
Proof.
intros D start Root U P Cut Run Low Bs Init Front KeyEarly Builder BufG Lo88 I0 MsgOk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
assert(Tf:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Time:forall s,reached sys_body first fresh_tx_call s ->lower<=clock s).
{ intros s At;pose proof(YaN _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
destruct(evaluate(fresh_tx_call,s))as[r t]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yb9r input ctxt s0 k first fin lower bs pl rows n bo arr rv D Root U P Tf Run Low Bs Init)
as(_ & _ & _ & target & _ & _ & _ & _ & Tg & _ & _ & _ & _ & _ & _ & TLo & THi & _).
exact(YluB first fin lower lo floor rv Lo88 I0 Cut
(Yf1U start first lower lo floor M Base Root U P Time Lo88)
(YfqU input ctxt s0 k first lower bs pl rows n bo arr target lo floor D Root U P Tf Low Bs Init Front KeyEarly Builder BufG
Tg ltac:(lia)ltac:(lia))
MsgOk Run).
Qed.
End QFX.

Module QGi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Import QBH QbF QcE.
Import QJX QaY QpH.
Import QOW QanP Qanu Qae.
Import QajC QaL Qg0 QG QMi QbK Qaj Qg7 QfO.
Import SourceSemantics Parameters.
Import alignment.
Import QcQ Qac Qaf Qad Qrv Qau QaL.
Import ffi.
Import Qf0 QaZ Qdy QiH QtI Qi9 Qnc Qdb.
Import QEM QjZ QDg Qao.
Open Scope N_scope.
Import QD1.
Definition Ye5Y(p:prog 64):bool:=match p with
|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "account_deployable")|_=>false end.
Example deployable_paths:mark_paths Ye5Y Ybe=[YqV++[seq_first;conditional_yes]].
Proof. vm_compute;reflexivity. Qed.
Theorem YlR9 {F}(en st:state 64 F)msg ptr p args:
code en=Yi ->Ya en(strlit "msg")msg ->Yra en msg ->
Yj en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
top_reached Ybe en p st ->YJ p(strlit "account_deployable")args ->False.
Proof.
intros C Msg Region Cell Low R Here.
destruct(Yfey _ _ _ _ R)as(ds & Fo).
assert(Mk:Ye5Y p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[Ye5Y];apply bool_decide_spec;reflexivity. }
pose proof(YeIu _ _ _ _(Yeud _ _ _ _ _ Fo)Mk)as In.
rewrite deployable_paths in In;destruct In as[<-|[]].
change(follows_route(YqV++[seq_first;conditional_yes])Yjo en p st)in Fo.
destruct(YQt _ _ _ _ _ _ Fo)as(b & u & Pre & Rest).
destruct(YPy en u b msg ptr C Msg Region Cell Pre)as(-> & Mu & Cu & _).
destruct Rest as(b1 & u1 & D1 & C1 & b2 & u2 & D2 & C2 & _).
rewrite(proj2 Ytt)in D1,C1;cbn[descend]in D1;injection D1 as <-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exact(proj2 route_parts E)].
cbn[descend]in D2;injection D2 as <-.
destruct(YcTJ _ _ _ _ _ _ C2)as(w & G & Br & _).
enough(w=n2w 0)by(subst w;exact(proj1 route_parts Br)).
change(eval u(Cmp Equal YX3(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval u YX3)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJb u _ 24 v V)as(m & Ptr & Read);unfold Ya in Ptr,Mu;rewrite Mu in Ptr;injection Ptr as <-;rewrite Cu in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
End QGi.

Module QF8.
Import QFM.
Import QGi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qxf QvL Qxk QfT QcT Qzq QfI QgF QbR QiW Qlb Qah QCb QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qax Qan QZ Qbw QaU Qaj Qcu QcI Qdg Qct QaN QaL Qch Qba Qs1 Qbi Qqj Qss QbK Qa0 Qee Qff QbY QQ Qda Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs Qbc QBt Qbt Qd8 QfC QCG Qab Qai QpR Qjb Qaf QfO Qao Qde QJ Qfj QCl Qac Qag QlA QbG QBU Qfo Qfk QbB QhG Qaa QaG Qg0 Qvc QG Qt4 QBB QcG QbJ Qlh Qad QFz QDg QFE Qam QpY QbU Qse Qae Qw3 QBn QhV QCi QCV QFi.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp. Open Scope N_scope. Local Opaque evaluate Yi. Import Qrm. Import QnN QaP. Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag. Import QJ Qaf QbU Qyg Quv. Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks QDY QDg Qbt.
Import QE8.
Import Parameters.
Import QD1 Qi9 QzB.
Open Scope N_scope.
Import QFu Qau QaN.
Local Opaque guestAst Yi.


Theorem YgaD input ctxt s0 k p en m:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p en ->Yeq2 en m.
Proof.
intros D R.
pose proof(YeD input ctxt s0 k _ _ en(strlit "ev")D R ltac:(cbn;tauto))as(ev & Ev).
pose proof(YeD input ctxt s0 k _ _ en(strlit "cur_cont")D R ltac:(cbn;tauto))as(cont & C).
pose proof(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D R ltac:(cbn;tauto))as(empty & E).
destruct(Yj en m 120)as[len]eqn:L;destruct(Yj en m 40)as[gas]eqn:G;destruct(Yj en m 48)as[bank]eqn:B.
exists len,gas,bank,ev,cont;split;[exact Ev|split;[exact C|split;[exists empty;exact E|auto]]].
Qed.


Import Qdy QeA Qo8 Qac Qnc.
End QF8.

Module QFY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Import QBH QbF QcE.
Import QJX QaY QpH.
Import QOW QanP Qanu Qae.
Import QajC QaL Qg0 QG QMi QbK Qaj Qg7 QfO.
Import SourceSemantics Parameters.
Import alignment.
Import QcQ Qac Qaf Qad Qrv Qau QaL.
Import ffi.
Import Qf0 QaZ Qdy QiH QtI Qi9 Qnc Qdb.
Import QEM QjZ QDg Qao.
Open Scope N_scope.
Import QD1.
Import QGi QFz QCV.
Lemma Yfdf {F}(en ret:state 64 F)out cell msg ptr:
mapped en ->Ya en(strlit "msg")msg ->Yra en msg ->Yj en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),ret) ->w2n cell+8<=w2n out ->w2n out+96<=dimword 64 ->
(forall p st args pc ls sh v u,top_reached Ybe en p st ->YJ p(strlit "process_message")args ->
QJ.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u cell=memory st cell) ->
memory ret cell=memory en cell.
Proof.
intros M Msg Reg Link Low Run Before Room Process;apply(YlzD en ret out cell M Run Before Room).
intros p st f args pc ls sh v u Kind Path Here Entry Call.
cbn[YdsU List.map List.In]in Kind;destruct Kind as[<-|[<-|[<-|[]]]].
- exfalso;exact(YlR9 en st msg ptr p args(proj1 M)Msg Reg Link Low Path Here).
- exfalso;exact(YlR7 en st msg ptr p args(proj1 M)Msg Reg Link Low Path Here).
- exact(Process _ _ _ _ _ _ _ _ Path Here Entry Call).
Qed.
End QFY.

Module QGj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFX QB8 QFw QFH Qcm Qwf Qdy Qbt.
Import lemmas.
Import SourceSemantics.
Import asm.
Import Parameters.
Import alignment.
Import Base.
Import QFM QGi Qxf QvL Qxk QfT QcT Qzq QfI QgF QbR.
Import QiW Qlb QY QT Qah QCb QA8 QBp QBK QU Qww.
Import Qtg Qbd Qt2 QtD QeM Qax Qan QZ Qbw QaU.
Import Qaj Qcu QcI Qdg Qct QaN QaL Qch Qba Qs1 Qbi Qqj.
Import Qss QbK Qa0 Qee Qff QbY QQ Qda Qh3 QdF Qo2.
Import Qdv Qrv QeZ QxU Ql8 Qcs Qbc Qat QBt Qd8 QfC QCG.
Import Qab Qai QpR Qjb Qaf QfO Qao Qde QJ Qfj.
Import QCl Qac Qag QlA QbG QBU Qfo Qfk QbB QhG Qaa QaG.
Import Qg0 QN Qvc QG Qt4 QBB QcG QbJ Qlh Qad QFz.
Import QDg QFE Qam QpY Qav QbU Qse Qae Qw3 QBn QhV.
Import QCi QCV QFi QaX Qak QhI QbD QdQ Qdr QgZ QcE Qbp.
Import Qrm QnN QaP QcW Qoe Qa2 Qks Qgg Qb1 Qmn Qeq.
Import Qce Qyg Quv Qwn Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt.
Import QB5 QlF Qdd Qmc QbF QjC QqC QqB Qj5 QyU QCO QB6.
Import QCZ QgB QCh QcK Qt1 Qcw ProtectedGlobal QyN QAF QeV QCP QEs.
Import QkK QEN LowCells QER QES QEt Qaw QEx QiP QbA QDY.
Import QE8 QD1 Qi9 QzB QFu Qau Qdb QeA QF8.
Import QFY QE3 QFt Qo8 Qnc QzH QpI QGh QGg Qc1 QeB Qbn.
Import QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0.
Import Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp QrB.
Import QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU Qx8.
Import QdV QBj Qip QsQ QAn Qnn QaB Qbm Qaq Qii QaT Qbb.
Import QaO Qa9 Qbo QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM QaS Qcg Qfz QbH Qc0 Qfa QfA Qbz QaZ.
Import Qa8 QbO QcS Qef QbI QdR QdD Qev Qco Qd4 Qdo.
Import Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ.
Import Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI.
Import Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP.
Import QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu.
Import Qci Qd5 Qhh Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr.
Import QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd.
Import Qe3 Qeb Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS.
Import Qcq Qjx QfE QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX.
Import QbN QF5 Qm8 QFA QuF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

Example message_floor:YbZk Ybe.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Definition YdG9 {F}(start first:state 64 F)lower(lo floor:word 64):=
forall w en z out msg,reached sys_body first Yg0 w ->reached Yg0 w Ybe en ->Yl en=Yl w ->
Ya w(strlit "m")msg ->Ya en(strlit "msg")msg ->reached QG.entry_call start Ybe en ->
evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->lower<=clock z ->
forall a,w2n lo<=w2n a ->w2n a+8<=w2n floor ->
forall p st args pc ls sh,top_reached Ybe en p st ->YJ p(strlit "process_message")args ->
QJ.entry_call st(strlit "process_message")args pc ls sh ->YgGY pc(set_locals ls(dec_clock st))a.

Theorem Yldz input ctxt s0 k first lower(lo floor:word 64)w en z out msg a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start sys_body first ->YdG9 start first(lower+1)lo floor ->
reached sys_body first Yg0 w ->reached Yg0 w Ybe en ->Yl en=Yl w ->
Ya w(strlit "m")msg ->Ya en(strlit "msg")msg ->reached QG.entry_call start Ybe en ->
evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->lower+1<=clock z ->
YaG(w2n floor)(globals en) ->w2n lo<=w2n a ->w2n a+8<=w2n floor ->memory z a=memory en a.
Proof.
intros D start U P Sys Core Site Local Link Nm Arg Entry Run Time(h & Hh & FlH & HiH)A1 A2.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Entry)as Me;pose proof(Yad _ _ _ D)as B.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Site)as AtW.
destruct(YJC start w msg(lower+1)M B AtW U P ltac:(pose proof(YaH _ _ _ _ Local);pose proof(evaluate_clock _ _ _ _ Run);lia)Nm)as(ptr & Good & Region & Field).
assert(Reg:Yra en msg)by(eapply Yad4;[exact(f_equal(@globals 64 _)Link)|exact Region]).
assert(Fld:Yj en msg 24=panSem.Word ptr)by(change(Yj(Yl en)msg 24=panSem.Word ptr);rewrite Link;exact Field).
destruct(YCf en z _(proj1 Me)Run)as(o & V & H & Fit);unfold ValWord in V;injection V as <-.
rewrite Hh in H;injection H as <-.
assert(Lim:w2n Yy=2952790016)by(vm_compute;reflexivity).
assert(Ss:scratchStart=2952790016)by(vm_compute;reflexivity).
specialize(Fit ltac:(lia)).
apply(Yfdf en z h a msg ptr Me Arg Reg Fld Good Run ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)).
intros p st args pc ls sh v u Path Here Enter Ev.
pose proof(YbAd Path)as R;pose proof(path_mapped _ _ _ _ Me R)as Ms.
destruct(YgGS en st msg ptr p args pc ls sh Me Arg Reg Fld(YgaD input ctxt s0 k _ en msg D Entry)Path Here Enter)as(Pc & Ready & Es).
pose proof(Core w en z h msg Site Local Link Nm Arg Entry Run Time a A1 A2 p st args pc ls sh Path Here Enter)as Resid.
destruct(YlSg start en z h lower msg ptr p st args pc ls sh a M B U P Entry ltac:(lia)Run Arg Reg Fld
(YgaD input ctxt s0 k _ en msg D Entry)Path Here Enter Resid)as(Res & ResL & Sites).
apply(YkhI st u args pc ls sh v a(proj1 Ms)Enter);[|exact Ev].
pose proof(Yfkp en st p _ args pc ls sh Path Here Enter)as Called.
split;[exact Ms|split;[exact Es|split;[lia|split;[exact Res|split;[exact ResL|split;[|split;[|exact(conj Sites Ready)]]]]]]].
2:{ intros site probe xs Av Callee;pose proof(Y2I _ _ _ _ _ Av)as Visit.
pose proof(YgLm _ _ _ _ _ _ _ _ Run(Qaa.Yn _ _ _ _ _ _ Called Visit)Callee)as Strict.
exact(YaM5 start _ pc(lower+1)site probe xs M B U P(Qaa.Yn _ _ _ _ _ _ Entry Called)Visit Callee ltac:(lia)). }
intros q probe Visit.
assert(Ce:code(set_locals ls(dec_clock st))=Yi)by(exact(proj1 Ms)).
destruct(YjRK _ probe pc q Ce ltac:(rewrite Pc;exact process_open_excluded)Visit)as(kind & b & ->).
pose proof(YkrZ _ _ _ _ _ _ _ _ _ Run(Qaa.Yn _ _ _ _ _ _ Called Visit))as Slack.
exact(YjLL start(set_locals ls(dec_clock st))pc(lower+1)M B U P(Qaa.Yn _ _ _ _ _ _ Entry Called)ltac:(rewrite Pc;exact process_open_excluded)_ probe Visit ltac:(lia)).
Qed.

 
Definition Ygqy {F}(first:state 64 F)lower lo floor:=
forall c y rv msg,reached sys_body first Yg0 c ->Ya c(strlit "m")msg ->
evaluate(Yg0,c)=(Some(panSem.Return rv),y) ->lower<=clock y ->
forall vs b ls rt v z,extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs ->
lookup_code Yi(strlit "process_message_call")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock c))=(Some(panSem.Return v),z) ->
YEV first lo floor(set_locals ls(dec_clock c)) ->YEV first lo floor z.

Lemma Yhf2:
Yg0=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]Yapu.
Proof. destruct actual_system_out_bind as(E1 & E2);rewrite<-E1;exact E2. Qed.

Theorem Yldx input ctxt s0 k first lower(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start sys_body first ->YdG9 start first(lower+1)lo floor ->
Ygqy first(lower+1)lo floor.
Proof.
intros D start U P Sys Core c y rv msg Route Mc RunR Ty vs b ls rt v z Args Look Get I.
pose proof I as(Mi & Bi & Si & Ai).
change(extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Mc;rewrite Mc in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(R0:reached Yg0 c(DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]Yapu)c)
by(rewrite<-Yhf2;exact(reached_root _ _)).
pose proof RunR as RunD;rewrite Yhf2 in RunD.
destruct(YeE _ _ _ _ _ _ _ _ _ _ R0 RunD)as(vs' & b' & ls' & rt' & v' & mid & last & Args' & Look' & Lc & Get' & _ & Tail & _ & Cl).
change(extra.OPT_MMAP(eval c)[Var Local(strlit "m")]=Some vs')in Args';cbn[extra.OPT_MMAP eval]in Args';rewrite Mc in Args';injection Args' as <-.
assert(Cc:code c=Yi)by(exact(proj1 Mi)).
unfold lookup_code in Look';rewrite Cc,Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as <- <- <-|discriminate Look'].
rewrite Get in Get';injection Get' as Ev Ez;subst v' mid.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tz:lower+1<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock z)in Le;lia. }
assert(Entry:reached QG.entry_call start Ybe en)
by(exact(Qaa.Yn _ _ _ _ _ _ Sys(Qaa.Yn _ _ _ _ _ _ Route Lc))).
destruct message_floor as(C1 & C2 & C3).
destruct(YCf en z v(proj1 Mi)Get)as(out & Vo & _ & _);subst v.
split;[exact(YP _ _ _ _ Get Mi)|split;[rewrite(evaluated_byte_order _ _ _ _ Get);exact Bi|split]].
- apply(Yg7U lo floor first en z Si).
intros a A1 A2.
exact(Yldz input ctxt s0 k first lower lo floor c en z out msg a D U P Sys Core Route Lc eq_refl Mc eq_refl Entry Get Tz Ai A1 A2).
- exact(Yhk Ybe en z _ _(proj1 Mi)C1 C2 C3 Ai Get).
Qed.

 
Theorem Ylag {F}(x y:state 64 F)lo floor rv:
88<=w2n lo ->YEV x lo floor x ->
evaluate(YaKT,x)=(Some(panSem.Return rv),y) ->
exists c q z msg,q=Yat7 /\reached YaKT x q c /\YEV x lo floor c /\
evaluate(q,c)=(Some(panSem.Return rv),z) /\Yl y=Yl z /\Ya c(strlit "m")msg.
Proof.
intros Lo88 I Run.
pose proof(reached_root YaKT x)as At.
assert(Fy:Yl y=Yl y)by reflexivity.
unfold YaKT in At,Run;cbn[Yh guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:YEV x lo floor ?c,Fy:Yl y=Yl ?zz,
Wm:Ya ?c(strlit "m")?mm |- _=>
exists c,q,zz,mm;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|split;[exact Fy|exact Wm]]]]]end.
Qed.

 
Theorem YluC {F}(first fin:state 64 F)lower lo floor rv:
88<=w2n lo ->YEV first lo floor first ->lower<=clock fin ->
Ye8L sys_body first first lo floor fresh_tx_call ->
Yer4 first lower lo floor ->Ygqy first lower lo floor ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
exists before last,reached sys_body first YeX before /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\Yl fin=Yl last /\
YEV first lo floor before.
Proof.
intros Lo88 I0 Cut FreshOk ExtOk MsgOk Run.
pose proof Run as Run0.
pose proof(reached_root sys_body first)as At0.
change(evaluate(Seq fresh_tx_call(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YaKT),first)
=(Some(panSem.Return rv),fin))in Run.
destruct(YaB fresh_tx_call _ first fin rv eq_refl Run)as(m1 & F1 & T1).
pose proof(FreshOk first m1(reached_child _ _ _ _ _ _ At0(seq_left_run _ _ _))F1 I0)as I1.
pose proof(reached_child _ _ _ _ _ _ At0(seq_right_run _ _ _ _ F1))as At1.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At1 T1)as(vs & b & ls & rt & v & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1(proj1 I1))in Look.
assert(Tmid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock mid)in Le;lia. }
pose proof(ExtOk m1 vs b ls rt mid v F1 Args Look Enter Get Tmid(YbPX first m1 _ lo floor eq_refl I1))as I2.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ipre:YEV first lo floor pre)by exact(YbPX first mid pre lo floor eq_refl I2).
destruct(Ylag pre last lo floor rv Lo88(Yg5Q pre lo floor first Ipre)Tail)as(c & q & z & msg & -> & AtQ & Ic & RunQ & Fz & Mc).
pose proof(Yg5R first pre c lo floor Ipre Ic)as Ic'.
pose proof(Yn _ _ _ _ _ _ Post AtQ)as AtC.
assert(Tz:lower<=clock z).
{ pose proof(YaN _ _ _ _ AtC)as T;rewrite Run0,RunQ in T;cbn[snd]in T;lia. }
destruct actual_system_out_bind as(E1 & E2).
assert(AtR:reached sys_body first Yg0 c)by(rewrite<-E1;exact AtC).
assert(RunR:evaluate(Yg0,c)=(Some(panSem.Return rv),z))by(rewrite<-E1;exact RunQ).
rewrite E2 in AtC,RunQ.
destruct(YeE _ _ _ _ _ _ _ _ _ _ AtC RunQ)as(vs2 & b2 & ls2 & rt2 & v2 & mid2 & last2 & Args2 & Look2 & Enter2 & Get2 & Post2 & Tail2 & Exit2 & Cl2).
rewrite(proj1(proj1 Ic'))in Look2.
pose proof(MsgOk c z rv msg AtR Mc RunR Tz vs2 b2 ls2 rt2 v2 mid2 Args2 Look2 Get2(YbPX first c _ lo floor eq_refl Ic'))as I3.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Ipre2:YEV first lo floor pre2)by exact(YbPX first mid2 pre2 lo floor eq_refl I3).
rewrite system_tail_shape in Tail2,Post2.
destruct(YaB panLang.Skip YeX pre2 last2 rv eq_refl Tail2)as(u & Sk & T3).
pose proof(reached_child _ _ _ _ _ _ Post2(seq_right_run _ _ _ _ Sk))as AtB.
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as <-.
exists pre2,last2;split;[exact AtB|split;[exact T3|split;[|exact Ipre2]]].
exact(eq_trans Exit(eq_trans Fz Exit2)).
Qed.

 
Theorem YluD input ctxt s0 k first fin lower bs pl rows n bo arr rv(lo floor:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body first ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower+1<=clock fin ->
evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) ->YEJ first bs pl rows n bo arr ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->
initialized_builder_tables first lo floor Yvp ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord floor) ->
88<=w2n lo ->YEV first lo floor first ->
YdG9 start first(lower+1)lo floor ->
exists before last,reached sys_body first YeX before /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\Yl fin=Yl last /\
YEV first lo floor before.
Proof.
intros D start Root U P Cut Run Low Bs Init Front KeyEarly Builder BufG Lo88 I0 Core.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
assert(Tf:lower+1<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Time:forall s,reached sys_body first fresh_tx_call s ->lower+1<=clock s).
{ intros s At;pose proof(YaN _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
destruct(evaluate(fresh_tx_call,s))as[r t]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yb9r input ctxt s0 k first fin(lower+1)bs pl rows n bo arr rv D Root U P Tf Run Low Bs Init)
as(_ & _ & _ & target & _ & _ & _ & _ & Tg & _ & _ & _ & _ & _ & _ & TLo & THi & _).
exact(YluC first fin(lower+1)lo floor rv Lo88 I0 Cut
(Yf1U start first(lower+1)lo floor M Base Root U P Time Lo88)
(YfqU input ctxt s0 k first(lower+1)bs pl rows n bo arr target lo floor D Root U P Tf Low Bs Init Front KeyEarly Builder BufG
Tg ltac:(lia)ltac:(lia))
(Yldx input ctxt s0 k first lower lo floor D U P Root Core)Run).
Qed.
End QGj.

Module QHD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 Qmc QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab.
Import Parameters.
Import alignment.
 
Import QpI QF2 Qrf Qmh Qiq QAF QEs.
Import QEN Qbi QkK QyU.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Section Reached.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:YoO root=true.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y5p g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaE(w_call W)YlE)(functions guestAst)=true.
Hypothesis ResA:YaoP W root start.
Hypothesis MSum:YaIt W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v.












 


End Reached.
End QHD.

Module QHE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 Qmc QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab.
Import Parameters.
Import alignment.
 
Import QpI QF2 Qrf Qmh Qiq QAF QEs.
Import QEN Qbi QkK QyU.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QHD Qax Qkc Qa1.
Section Selector.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:YoO root=true.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y5p g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaE(w_call W)YlE)(functions guestAst)=true.
Hypothesis ResA:YaoP W root start.
Hypothesis MSum:YaIt W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v.

 
Definition Yk4W(p:prog 64):bool:=match p with
| If _(Seq panLang.Skip(Seq(panLang.Call _ f _)_))_=>bool_decide(f=strlit "frame_epilogue") |_=>false end.
Fixpoint sel_callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>sel_callees b | Seq a b|If _ a b=>sel_callees a++sel_callees b | DecCall _ _ g _ b=>g::sel_callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>sel_callees h |_=>[]end | _=>[]end.
Definition Yg3i(f:funname)(l:list funname):=existsb(fun g=>bool_decide(g=f))l.
Definition Yk4X:=map(fun it=>(fst it,sel_callees(fst(snd(snd it)))))(functions guestAst).
Fixpoint sel_grow(n:nat)(bad:list funname):=match n with O=>bad
|S n=>sel_grow n(bad++map fst(filter(fun it=>negb(Yg3i(fst it)bad) &&existsb(fun g=>Yg3i g bad)(snd it))Yk4X))end.














 



 



 


End Selector.
End QHE.

Module QIj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI QbD QdQ QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks.
Import Parameters.
Import QpI QF2.
Import Qrf Qmh Qiq QEt QEx.
Import QDY QHE QHD Qax Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section PmReach.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:YoO root=true.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y5p g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaE(w_call W)YlE)(functions guestAst)=true.
Hypothesis ResA:YaoP W root start.
Hypothesis MSum:YaIt W root start.
Hypothesis ResLA:YbjQ W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YJ p g args ->
entry_call s g args q ls rt ->forall a,low a ->YeI q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YJ p(strlit "child_message")args ->
exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ymh)u ->exists hp fp sp,YaL u hp fp sp /\YbK hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v.
















 


End PmReach.
End QIj.

Module QGD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
















Section Certified.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N).
Hypothesis C:code en=Yi.
Hypothesis Marks:YjK[]root=true.
Hypothesis Pure:YhO root=true.
Hypothesis No:excludes_site YlV Yl9 root=true.
Hypothesis Init:YaG low(globals en).








End Certified.

 
End QGD.

Module QGz.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import Ast.
Import Qdc QkK Qpy QCO Qh7 Qj0 Qcw Qa3 Ql5 QGD.
Open Scope N_scope.
 
Fixpoint av_closure(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>
match todo with[]=>seen|f::r=>if in_wn f then av_closure n seen r else if existsb(fun g=>bool_decide(g=f))seen then av_closure n seen r
else av_closure n(f::seen)(callees(YbbR f)++r)end end.
Definition Ykao:=Eval vm_compute in av_closure 20000[] [strlit "process_message"].
Section Sites.
Let isW(_:funname):=false. Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Let spec(_:funname):list(nat*N):=[]. Let inS(_:funname):=true. Let stat:renv:=[].
 
Fixpoint site_marks(se:senv)(env ix:renv)(p:prog 64):list bool:=match p with
| Seq a b=>site_marks se env ix a ++ site_marks se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_marks se env ix a ++ site_marks se env ix b
| While g b=>site_marks se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_marks((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_marks((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_marks(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[]end
| panLang.Store de dv=>if YaHu de dv||mark_store(panLang.Store de dv)then[]else
[match vsize se dv with Some n=>YNq stat env ix de(8*n) |None=>false end]
| StoreByte de _=>[YNq stat env ix de 1]
| _=>[]end.
End Sites.
Definition fparams(f:funname):senv:=match List.find(fun x=>bool_decide(fst x=f))(functions guestAst)with
| Some(_,(ps,_))=>ps | None=>[]end.








 



 
Inductive bucket:=BCert|BGlobal|BParam|BLocal|BLoad|BOther.
Fixpoint YafF(e:exp 64):option(bool*varname):=match e with
| Var Global g=>Some(true,g) | Var Local x=>Some(false,x) | Op _(a::_)=>YafF a | _=>None end.
Fixpoint is_load(e:exp 64):bool:=match e with panLang.Load _ _=>true | Op _(a::_)=>is_load a | _=>false end.
Definition classify(ps:senv)(ok:bool)(de:exp 64):bucket:=
if ok then BCert else match YafF de with
| Some(true,_)=>BGlobal
| Some(false,x)=>if existsb(fun p=>bool_decide(fst p=x))ps then BParam else BLocal
| None=>if is_load de then BLoad else BOther end.
Section Buckets.
Let isW(_:funname):=false. Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Let spec(_:funname):list(nat*N):=[]. Let inS(_:funname):=true. Let stat:renv:=[].
Fixpoint site_buckets(ps se:senv)(env ix:renv)(p:prog 64):list bucket:=match p with
| Seq a b=>site_buckets ps se env ix a ++ site_buckets ps se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_buckets ps se env ix a ++ site_buckets ps se env ix b
| While g b=>site_buckets ps se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_buckets ps((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_buckets ps((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_buckets ps(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[]end
| panLang.Store de dv=>if YaHu de dv||mark_store(panLang.Store de dv)then[]else
[classify ps(match vsize se dv with Some n=>YNq stat env ix de(8*n) |None=>false end)de]
| StoreByte de _=>[classify ps(YNq stat env ix de 1)de]
| _=>[]end.
End Buckets.
Definition YhAk:=List.concat(List.map(fun f=>site_buckets(fparams f)(fparams f)[] [](YbbR f))Ykao).
Definition bcount b:=List.length(List.filter(fun x=>match x,b with
|BCert,BCert|BGlobal,BGlobal|BParam,BParam|BLocal,BLocal|BLoad,BLoad|BOther,BOther=>true |_,_=>false end)YhAk).
Definition partition:=Eval vm_compute in(bcount BCert,bcount BGlobal,bcount BParam,bcount BLocal,bcount BLoad,bcount BOther).
End QGz.

Module QGA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh QzX QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa QdO Qkt QeO.
Import QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT.
Import Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI.
Import PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont.
Import Qrj QeV Qnv SiteEm Qrz QrD QrH QsP QhS.
Import QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF.
Import Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx.
Import QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw.
Import Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt.
Import Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP.
Import Qq9 Qln Qw6 Qw9 QmX QCY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Section W.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Variable want:exp 64->exp 64->bool.
Fixpoint chkw(se:senv)(env ix:renv)(p:prog 64):bool:=match p with
| Seq a b=>chkw se env ix a && chkw se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>chkw se env ix a && chkw se env ix b
| While g b=>chkw se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>chkw((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>callok isW wreq spec inS stat env ix f args && chkw((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>callok isW wreq spec inS stat env ix f args && match o with Some(_,Some(_,(key,h)))=>chkw(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>true end
| panLang.Store de dv=>if want de dv then match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>YNq stat env ix de(8*n) |None=>false end end else true
| StoreByte de dv=>if want de dv then YNq stat env ix de 1 else true
| _=>true end.
Definition fcheckw(f:funname):bool:=match FLOOKUP Yi f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && chkw ps(env0 spec f)[]bd |None=>false end.






Section WAct.
Context {F:Type}(H L:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGLo L stat s.




End WAct.




Section WGlobal.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis Root:chkw se0 en0[]rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckw f=true.






End WGlobal.
End W.
End QGA.

Module QGR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh QGA QGD QGz.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QzX QbU QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL.
Import QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt.
Import QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw.
Import QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw.
Import QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI.
Import RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH QsP.
Import QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5.
Import QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy.
Import Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr.
Import Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9.
Import Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB.
Import QdP Qq9 Qln Qw6 Qw9 QmX QCY Qlb QiB Qf1 Qcm.
Import QaS QGj Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu QfC.
Import QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk.
Import QfT QcT Qzq QfI QgF QbR QiW QCb QA8 QBp.
Import QBK Qww Qtg Qbd Qt2 QtD QeM Qan QaU Qaj.
Import QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3.
Import QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai.
Import QpR Qjb QfO Qde Qfj QCl QlA QbG QBU Qfo.
Import Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz.
Import QDg QFE QpY Qav Qse Qw3 QBn QhV QCi QCV QFi.
Import QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks Qgg.
Import Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5 Qmc.
Import QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN QAF.
Import QCP QEs QkK QEN LowCells QER QES QEt QEx QiP QbA QDY.
Import QE8 QD1 Qi9 QzB QFu Qau Qdb QeA QF8.
Import QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn.
Import QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0.
Import Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp QrB.
Import QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU Qx8.
Import QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb QaO.
Import Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh QgL Qgu.
Import QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef.
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8.
Import QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO Qfs.
Import QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2.
Import Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN.
Import Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3.
Import Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC.
Import Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx.
Import QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA Qdw.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA QuF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Fixpoint shape_eqb(a b:shape):bool:=match a,b with
| panLang.One,panLang.One=>true
| panLang.Comb l1,panLang.Comb l2=>(fix go l1 l2:=match l1,l2 with[]%list,[]%list=>true |x::xs,y::ys=>shape_eqb x y && go xs ys |_,_=>false end)l1 l2
| _,_=>false end.
Definition YhKi(a b:binop):bool:=match a,b with asm.Add,asm.Add|asm.Sub,asm.Sub|asm.And,asm.And|asm.Or,asm.Or|asm.Xor,asm.Xor=>true |_,_=>false end.
Definition Yh42(a b:cmp):bool:=match a,b with asm.Equal,asm.Equal|asm.Lower,asm.Lower|asm.Less,asm.Less|asm.Test,asm.Test|asm.NotEqual,asm.NotEqual|asm.NotLower,asm.NotLower|asm.NotLess,asm.NotLess|asm.NotTest,asm.NotTest=>true |_,_=>false end.
Definition vk_eqb(a b:varkind):bool:=match a,b with panLang.Local,panLang.Local|panLang.Global,panLang.Global=>true |_,_=>false end.
Fixpoint exp_eqb(a b:exp 64):bool:=match a,b with
| panLang.Const w1,panLang.Const w2=>N.eqb(w2n w1)(w2n w2)
| Var k1 x1,Var k2 x2=>vk_eqb k1 k2 && bool_decide(x1=x2)
| RField i1 e1,RField i2 e2=>N.eqb i1 i2 && exp_eqb e1 e2
| panLang.Load s1 e1,panLang.Load s2 e2=>shape_eqb s1 s2 && exp_eqb e1 e2
| Load32 e1,Load32 e2=>exp_eqb e1 e2
| LoadByte e1,LoadByte e2=>exp_eqb e1 e2
| Op o1 l1,Op o2 l2=>YhKi o1 o2 &&(fix go l1 l2:=match l1,l2 with[]%list,[]%list=>true |x::xs,y::ys=>exp_eqb x y && go xs ys |_,_=>false end)l1 l2
| Panop panLang.Mul l1,Panop panLang.Mul l2=>(fix go l1 l2:=match l1,l2 with[]%list,[]%list=>true |x::xs,y::ys=>exp_eqb x y && go xs ys |_,_=>false end)l1 l2
| Cmp c1 x1 y1,Cmp c2 x2 y2=>Yh42 c1 c2 && exp_eqb x1 x2 && exp_eqb y1 y2
| BaseAddr,BaseAddr|TopAddr,TopAddr|BytesInWord,BytesInWord=>true
| _,_=>false end.

Section Pairs.
Let stat:renv:=[].
Fixpoint site_pairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>site_pairs se env ix a ++ site_pairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>site_pairs se env ix a ++ site_pairs se env ix b
| While g b=>site_pairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>site_pairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>site_pairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>site_pairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[]end
| panLang.Store de dv=>[(de,dv,match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>YNq stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,YNq stat env ix de 1)]
| _=>[]end.
End Pairs.
Definition same_site(a b:exp 64*exp 64):bool:=exp_eqb(fst a)(fst b) && exp_eqb(snd a)(snd b).
Definition YhNo(ps:senv)(bd:prog 64):exp 64->exp 64->bool:=
let xs:=site_pairs ps[] []bd in
fun de dv=>existsb(fun t=>same_site(fst t)(de,dv))xs && forallb(fun t=>negb(same_site(fst t)(de,dv)) || snd t)xs.
Definition wantf(f:funname):exp 64->exp 64->bool:=match FLOOKUP Yi f with
| Some(ps,(bd,_))=>YhNo ps bd |None=>fun _ _=>false end.










Section SiteClass.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N).
Hypothesis C:code en=Yi.
Hypothesis Marks:YjK[]root=true.
Hypothesis Pure:YhO root=true.
Hypothesis No:excludes_site YlV Yl9 root=true.
Hypothesis Init:YaG low(globals en).






End SiteClass.

 
End QGR.

Module QHQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QAN QGD QGR Qlb QiB Qax Qf1.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa QdO Qkt QeO.
Import QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT.
Import Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI.
Import PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont.
Import Qrj QeV Qnv SiteEm Qrz QrD QrH QsP QhS.
Import QgM QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc.
Import QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV.
Import CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz.
Import Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf.
Import Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9.
Import Qln Qw6 Qw9 QmX QCY QGA QGz QzX Qcm QaS QGj.
Import Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu QfC QFX.
Import QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk QfT QcT.
Import Qzq QfI QgF QbR QiW QCb QA8 QBp QBK Qww.
Import Qtg Qbd Qt2 QtD QeM Qan QaU Qaj QaN Qch.
Import Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3 QdF Qo2.
Import Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai QpR Qjb.
Import QfO Qde Qfj QCl QlA QbG QBU Qfo Qfk QbB.
Import QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz QDg QFE.
Import QpY Qav Qse Qw3 QBn QhV QCi QCV QFi QbD QdQ.
Import Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks Qgg Qb1 Qmn.
Import Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5 Qmc QqC QqB.
Import QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN QAF QCP QEs.
Import QkK QEN LowCells QER QES QEt QEx QiP QbA QDY QE8.
Import QD1 Qi9 QzB QFu Qau Qdb QeA QF8 QFY.
Import QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn QbX Qb5.
Import Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0 Qcp Qtn.
Import Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp QrB QoD QBX.
Import QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU Qx8 QdV QBj.
Import Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb QaO Qa9 QAY.
Import QuB QBv Qar QaI QbT QF4 QfV Qfh QgL Qgu QaM Qcg.
Import Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef QbI QdR.
Import QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB.
Import QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX.
Import Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf.
Import Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 Qhv.
Import Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck.
Import Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx QcV Qdk.
Import Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA Qdw QfN QfW.
Import Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA QuF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 



Section GTL.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F)(L:N).
Hypothesis C:code e=Yi.
Hypothesis HAg:forall g x(s:state 64 F),lreach b e(panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x])s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.








End GTL.

 







 



Import QGj Qbt.



Import QGz.
 
End QHQ.

Module Qso.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QAN QiZ QbP Qj4 Qmc Qaw Qks Qam Qav QcL Qax QG QGz.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import QGD QGR Qlb QiB Qf1 QT QN QU QbV Qa2 Qbw Qbp.
Import QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK.
Import Qa1 QJ Qac QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad.
Import Qae Qaa QdO Qkt QeO QbF QfF Qay QaH Qak QeN QiY.
Import QaV Qjt QjE QdS QgR Qer QeL Qbv Qao Qbg.
Import Qa6 Qab Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX.
Import Qh9 Qbe Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7.
Import QcZ Qbq QsI RunInvCont Qrj QeV Qnv SiteEm Qrz.
Import QrD QrH QsP QhS QgM QqO QrS Ql1 Qqo QrL Qrf Qiq.
Import QjC Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI.
Import Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY QGA QzX Qcm.
Import QaS QGj Qbt QbJ QDI Qdg Qct QbO QcI Qcu QfC.
Import QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk QfT.
Import QcT Qzq QfI QgF QbR QiW QCb QA8 QBp QBK.
Import Qww Qtg Qbd Qt2 QtD QeM Qan QaU Qaj QaN.
Import Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3 QdF.
Import Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai QpR.
Import Qjb QfO Qde Qfj QCl QlA QbG QBU Qfo Qfk.
Import QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz QDg.
Import QFE QpY Qse Qw3 QBn QhV QCi QCV QFi QbD QdQ.
Import Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qgg Qb1 Qmn Qeq.
Import Qce Qyg Quv Qwn Qs6 Qwt QB5 QqC QqB QyU QCO.
Import QB6 QCZ QgB QCh QcK Qt1 QyN QAF QCP QEs QkK QEN.
Import LowCells QER QES QEt QEx QiP QbA QDY QE8 QD1.
Import Qi9 QzB QFu Qau Qdb QeA QF8 QFY QE3 QFt.
Import Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn QbX Qb5 Qas Qaz.
Import Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0 Qcp Qtn Qd2 QgC.
Import Qb4 Qbk Qby Qrw QqA Qym QAp QrB QoD QBX QC5 Qem.
Import Qrc QqY QdU QdJ Qc4 QhA QeU Qx8 QdV QBj Qip QsQ.
Import QAn Qnn Qbm Qaq Qii QaT Qbb QaO Qa9 QAY QuB QBv.
Import Qar QaI QbT QF4 QfV Qfh QgL Qgu QaM Qcg Qfz QbH.
Import Qc0 Qfa QfA QaZ Qa8 QcS Qef QbI QdR QdD Qev.
Import Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH.
Import Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qhc.
Import Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 Qhv Qb2 Qhl.
Import QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi Qdm.
Import Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx QcV Qdk Qa4 Qfp.
Import Qhy Qfv QfS Qcq Qjx QfE QcA Qdw QfN QfW Qjk QgJ.
Import Qlj Qdj QtX QbN QF5 Qm8 QFA QuF QHQ QeS QmZ.
Import QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil QmH QhB.
Import QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj Ql6 Qkk.
Import QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1 QaY Qd3.
Import QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO QoN QpC.
Import QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT Qjm Qwj.
Import Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition cck:=strlit "cur_cont".
Definition YfZI(a:prog 64):bool:=match a with panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "frame_open") |_=>false end.
Definition cpost(d:nat)(fl:bool)(a:prog 64):bool:=YfZI a || (fl && gk d cck a).
Fixpoint ctr(d:nat)(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctr d se fl a && ctr d se(cpost d fl a)b
| If _ a b=>ctr d se fl a && ctr d se fl b
| While _ b=>ctr d se(fl && gk d cck b)b
| Dec y sh _ b=>ctr d((y,sh)::se)fl b
| DecCall y sh f _ b=>ctr d((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && preserves_key cck d f))b
| panLang.Call o f _=>match o with Some(_,Some(_,(key,h)))=>ctr d(srem key se)(fl && preserves_key cck d f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl && (c+1<=?104)else true |None=>true end
| _=>true end.
Definition YcQR(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "frame_open") |_=>false end.













Lemma entry_sok {F}(s:state 64 F)f args bd ls rt:code s=Yi ->QJ.entry_call s f args bd ls rt ->sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs & Av & Lk & _);unfold lookup_code in Lk;rewrite C in Lk.
unfold params;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate Lk].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in Lk;[injection Lk as <- <- <-|discriminate Lk].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x sh G;destruct(Yby3 ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
- exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YaxX _ _ j _ _ Rel Nj Nv))].
- apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(YNu _ _ Rel);lia.
Qed.

Section CT.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->YcQR q=true ->mapped s /\Y7 s.








End CT.

 



 
End Qso.

Module QHR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QAN QiZ QbP Qj4 Qmc Qaw Qks Qam Qav QcL Qax QG QGz Qso Qah Qdc.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import QGD QGR Qlb QiB Qf1 QT QN QU QbV Qa2 Qbw Qbp.
Import QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK.
Import Qa1 QJ Qac QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad.
Import Qae Qaa QdO Qkt QeO QbF QfF Qay QaH Qak QeN QiY.
Import QaV Qjt QjE QdS QgR Qer QeL Qbv Qao Qbg.
Import Qa6 Qab Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX.
Import Qh9 Qbe Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7.
Import QcZ Qbq QsI RunInvCont Qrj QeV Qnv SiteEm Qrz.
Import QrD QrH QsP QhS QgM QqO QrS Ql1 Qqo QrL Qrf Qiq.
Import QjC Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI.
Import Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY QGA QzX Qcm.
Import QaS QGj Qbt QbJ QDI Qdg Qct QbO QcI Qcu QfC.
Import QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk QfT.
Import QcT Qzq QfI QgF QbR QiW QCb QA8 QBp QBK.
Import Qww Qtg Qbd Qt2 QtD QeM Qan QaU Qaj QaN.
Import Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3 QdF.
Import Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai QpR.
Import Qjb QfO Qde Qfj QCl QlA QbG QBU Qfo Qfk.
Import QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz QDg.
Import QFE QpY Qse Qw3 QBn QhV QCi QCV QFi QbD QdQ.
Import Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qgg Qb1 Qmn Qeq.
Import Qce Qyg Quv Qwn Qs6 Qwt QB5 QqC QqB QyU QCO.
Import QB6 QCZ QgB QCh QcK Qt1 QyN QAF QCP QEs QkK QEN.
Import LowCells QER QES QEt QEx QiP QbA QDY QE8 QD1.
Import Qi9 QzB QFu Qau Qdb QeA QF8 QFY QE3 QFt.
Import Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn QbX Qb5 Qas Qaz.
Import Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0 Qcp Qtn Qd2 QgC.
Import Qb4 Qbk Qby Qrw QqA Qym QAp QrB QoD QBX QC5 Qem.
Import Qrc QqY QdU QdJ Qc4 QhA QeU Qx8 QdV QBj Qip QsQ.
Import QAn Qnn Qbm Qaq Qii QaT Qbb QaO Qa9 QAY QuB QBv.
Import Qar QaI QbT QF4 QfV Qfh QgL Qgu QaM Qcg Qfz QbH.
Import Qc0 Qfa QfA QaZ Qa8 QcS Qef QbI QdR QdD Qev.
Import Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH.
Import Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qhc.
Import Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 Qhv Qb2 Qhl.
Import QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi Qdm.
Import Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx QcV Qdk Qa4 Qfp.
Import Qhy Qfv QfS Qcq Qjx QfE QcA Qdw QfN QfW Qjk QgJ.
Import Qlj Qdj QtX QbN QF5 Qm8 QFA QuF QHQ QeS QmZ.
Import QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil QmH QhB.
Import QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj Ql6 Qkk.
Import QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1 QaY Qd3.
Import QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO QoN QpC.
Import QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT Qjm Qwj.
Import Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Fixpoint writes_g(g:varname)(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>writes_g g a||writes_g g b
| While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>writes_g g b
| panLang.Call(Some(Some(Global,k),h))_ _=>bool_decide(k=g)||match h with Some(_,(_,b))=>writes_g g b |None=>false end
| panLang.Call(Some(_,Some(_,(_,b))))_ _=>writes_g g b
| Assign Global k _=>bool_decide(k=g)
| _=>false end.
Definition fnames:=map fst(functions guestAst).
Definition inl(l:list funname)(f:funname):bool:=existsb(fun g=>bool_decide(g=f))l.
Fixpoint grow(n:nat)(R:list funname):list funname:=match n with O=>R |S n=>
grow n(R++List.filter(fun f=>negb(inl R f) && existsb(inl R)(callees(YbbR f)))fnames)end.
Definition YikD:=Eval vm_compute in grow 40(List.filter(fun f=>writes_g cck(YbbR f))fnames).
Definition callowK(f:funname):bool:=negb(inl YikD f).


 
Fixpoint nofall(p:prog 64):bool:=match p with
| panLang.Return _|Raise _ _=>true
| Seq a b=>nofall a || nofall b
| If _ a b=>nofall a && nofall b
| _=>false end.


Definition dest_ok(dst:option(varkind*varname)):bool:=match dst with Some(Global,k)=>negb(bool_decide(k=cck)) |_=>true end.
Definition YiZM(a:prog 64):bool:=match a with panLang.Call(Some(dst,Some(_,(_,h))))f _=>callowK f && nofall h && dest_ok dst |_=>false end.




Fixpoint kk(p:prog 64):bool:=keeps_key cck callowK p || YiZM p || match p with
| Seq a b=>kk a && kk b
| If _ a b=>kk a && kk b
| Dec _ _ _ b=>kk b
| DecCall _ _ f _ b=>callowK f && kk b
| _=>false end.


Definition kpost(fl:bool)(a:prog 64):bool:=YfZI a || (fl && kk a).
Fixpoint ctk(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctk se fl a && ctk se(kpost fl a)b
| If _ a b=>ctk se fl a && ctk se fl b
| While _ b=>ctk se(fl && keeps_key cck callowK b)b
| Dec y sh _ b=>ctk((y,sh)::se)fl b
| DecCall y sh f _ b=>ctk((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && callowK f))b
| panLang.Call o f _=>match o with Some(_,Some(_,(key,h)))=>ctk(srem key se)(fl && callowK f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl && (c+1<=?104)else true |None=>true end
| _=>true end.



Section CK.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->YcQR q=true ->mapped s /\Y7 s.








End CK.

 
End QHR.

Module QIk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QAN QiZ QbP Qj4 Qmc Qaw Qks Qam Qav QcL Qax QG QGz Qso Qah Qdc QHR.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import QGD QGR Qlb QiB Qf1 QT QN QU QbV Qa2 Qbw Qbp.
Import QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK.
Import Qa1 QJ Qac QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad.
Import Qae Qaa QdO Qkt QeO QbF QfF Qay QaH Qak QeN QiY.
Import QaV Qjt QjE QdS QgR Qer QeL Qbv Qao Qbg.
Import Qa6 Qab Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX.
Import Qh9 Qbe Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7.
Import QcZ Qbq QsI RunInvCont Qrj QeV Qnv SiteEm Qrz.
Import QrD QrH QsP QhS QgM QqO QrS Ql1 Qqo QrL Qrf Qiq.
Import QjC Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI.
Import Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY QGA QzX Qcm.
Import QaS QGj Qbt QbJ QDI Qdg Qct QbO QcI Qcu QfC.
Import QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk QfT.
Import QcT Qzq QfI QgF QbR QiW QCb QA8 QBp QBK.
Import Qww Qtg Qbd Qt2 QtD QeM Qan QaU Qaj QaN.
Import Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3 QdF.
Import Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai QpR.
Import Qjb QfO Qde Qfj QCl QlA QbG QBU Qfo Qfk.
Import QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz QDg.
Import QFE QpY Qse Qw3 QBn QhV QCi QCV QFi QbD QdQ.
Import Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qgg Qb1 Qmn Qeq.
Import Qce Qyg Quv Qwn Qs6 Qwt QB5 QqC QqB QyU QCO.
Import QB6 QCZ QgB QCh QcK Qt1 QyN QAF QCP QEs QkK QEN.
Import LowCells QER QES QEt QEx QiP QbA QDY QE8 QD1.
Import Qi9 QzB QFu Qau Qdb QeA QF8 QFY QE3 QFt.
Import Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn QbX Qb5 Qas Qaz.
Import Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0 Qcp Qtn Qd2 QgC.
Import Qb4 Qbk Qby Qrw QqA Qym QAp QrB QoD QBX QC5 Qem.
Import Qrc QqY QdU QdJ Qc4 QhA QeU Qx8 QdV QBj Qip QsQ.
Import QAn Qnn Qbm Qaq Qii QaT Qbb QaO Qa9 QAY QuB QBv.
Import Qar QaI QbT QF4 QfV Qfh QgL Qgu QaM Qcg Qfz QbH.
Import Qc0 Qfa QfA QaZ Qa8 QcS Qef QbI QdR QdD Qev.
Import Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH.
Import Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qhc.
Import Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 Qhv Qb2 Qhl.
Import QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi Qdm.
Import Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx QcV Qdk Qa4 Qfp.
Import Qhy Qfv QfS Qcq Qjx QfE QcA Qdw QfN QfW Qjk QgJ.
Import Qlj Qdj QtX QbN QF5 Qm8 QFA QuF QHQ QeS QmZ.
Import QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil QmH QhB.
Import QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj Ql6 Qkk.
Import QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1 QaY Qd3.
Import QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO QoN QpC.
Import QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT Qjm Qwj.
Import Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Fixpoint ctkn(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctkn se fl a && ctkn se(kpost fl a)b
| If _ a b=>ctkn se fl a && ctkn se fl b
| While _ b=>ctkn se(fl && keeps_key cck callowK b)b
| Dec y sh _ b=>ctkn((y,sh)::se)fl b
| DecCall y sh f _ b=>(negb(bool_decide(f=strlit "frame_start")) || fl) && ctkn((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && callowK f))b
| panLang.Call o f _=>(negb(bool_decide(f=strlit "frame_start")) || fl) && match o with Some(_,Some(_,(key,h)))=>ctkn(srem key se)(fl && callowK f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl && (c+1<=?104)else true |None=>true end
| _=>true end.




Section CKN.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->YcQR q=true ->mapped s /\Y7 s.










End CKN.



 
End QIk.

Module QIw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QAN QiZ QbP Qj4 Qmc Qaw Qks Qam Qav QcL Qax QG QGz Qso Qah Qdc QHR.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import QGD QGR Qlb QiB Qf1 QT QN QU QbV Qa2 Qbw Qbp.
Import QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK.
Import Qa1 QJ Qac QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad.
Import Qae Qaa QdO Qkt QeO QbF QfF Qay QaH Qak QeN QiY.
Import QaV Qjt QjE QdS QgR Qer QeL Qbv Qao Qbg.
Import Qa6 Qab Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX.
Import Qh9 Qbe Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7.
Import QcZ Qbq QsI RunInvCont Qrj QeV Qnv SiteEm Qrz.
Import QrD QrH QsP QhS QgM QqO QrS Ql1 Qqo QrL Qrf Qiq.
Import QjC Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI.
Import Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY QGA QzX Qcm.
Import QaS QGj Qbt QbJ QDI Qdg Qct QbO QcI Qcu QfC.
Import QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk QfT.
Import QcT Qzq QfI QgF QbR QiW QCb QA8 QBp QBK.
Import Qww Qtg Qbd Qt2 QtD QeM Qan QaU Qaj QaN.
Import Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3 QdF.
Import Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai QpR.
Import Qjb QfO Qde Qfj QCl QlA QbG QBU Qfo Qfk.
Import QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz QDg.
Import QFE QpY Qse Qw3 QBn QhV QCi QCV QFi QbD QdQ.
Import Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qgg Qb1 Qmn Qeq.
Import Qce Qyg Quv Qwn Qs6 Qwt QB5 QqC QqB QyU QCO.
Import QB6 QCZ QgB QCh QcK Qt1 QyN QAF QCP QEs QkK QEN.
Import LowCells QER QES QEt QEx QiP QbA QDY QE8 QD1.
Import Qi9 QzB QFu Qau Qdb QeA QF8 QFY QE3 QFt.
Import Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn QbX Qb5 Qas Qaz.
Import Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0 Qcp Qtn Qd2 QgC.
Import Qb4 Qbk Qby Qrw QqA Qym QAp QrB QoD QBX QC5 Qem.
Import Qrc QqY QdU QdJ Qc4 QhA QeU Qx8 QdV QBj Qip QsQ.
Import QAn Qnn Qbm Qaq Qii QaT Qbb QaO Qa9 QAY QuB QBv.
Import Qar QaI QbT QF4 QfV Qfh QgL Qgu QaM Qcg Qfz QbH.
Import Qc0 Qfa QfA QaZ Qa8 QcS Qef QbI QdR QdD Qev.
Import Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH.
Import Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qhc.
Import Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 Qhv Qb2 Qhl.
Import QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi Qdm.
Import Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx QcV Qdk Qa4 Qfp.
Import Qhy Qfv QfS Qcq Qjx QfE QcA Qdw QfN QfW Qjk QgJ.
Import Qlj Qdj QtX QbN QF5 Qm8 QFA QuF QHQ QeS QmZ.
Import QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil QmH QhB.
Import QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj Ql6 Qkk.
Import QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1 QaY Qd3.
Import QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO QoN QpC.
Import QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT Qjm Qwj.
Import Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QIk QGE QGM QvP QGY QkI QF2 QGQ QHn Qmh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition fexc:=strlit "frame_exception".






 







 


 



 
Fixpoint ctkr(r:funname)(se:senv)(fl:bool)(p:prog 64):bool:=match p with
| Seq a b=>ctkr r se fl a && ctkr r se(kpost fl a)b
| If _ a b=>ctkr r se fl a && ctkr r se fl b
| While _ b=>ctkr r se(fl && keeps_key cck callowK b)b
| Dec y sh _ b=>ctkr r((y,sh)::se)fl b
| DecCall y sh f _ b=>(negb(bool_decide(f=r)) || fl) && ctkr r((y,sh)::se)(bool_decide(f=strlit "frame_open") || (fl && callowK f))b
| panLang.Call o f _=>(negb(bool_decide(f=r)) || fl) && match o with Some(_,Some(_,(key,h)))=>ctkr r(srem key se)(fl && callowK f)h |_=>true end
| panLang.Store de dv=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl && match vsize se dv with Some n=>c+8*n<=?104 |None=>false end else true |None=>true end
| StoreByte de _=>match gform de with Some(g,c)=>if bool_decide(g=cck)then fl && (c+1<=?104)else true |None=>true end
| _=>true end.


Section CKR.
Context {F:Type}(fr:funname)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HO:forall q(s:state 64 F),lreach b e q s ->YcQR q=true ->mapped s /\Y7 s.




End CKR.



Section Act.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis C:code en=Yi.
Hypothesis HOall:forall q0 t,reached root en q0 t ->YcQR q0=true ->mapped t /\Y7 t.


 


 


 


 


 


End Act.
End QIw.

Module Qi8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QAN QiZ QbP Qj4 Qmc Qaw Qks Qam Qav QcL Qax QG QGz Qso Qah Qdc QHR.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import QGD QGR Qlb QiB Qf1 QT QN QU QbV Qa2 Qbw Qbp.
Import QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK.
Import Qa1 QJ Qac QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad.
Import Qae Qaa QdO Qkt QeO QbF QfF Qay QaH Qak QeN QiY.
Import QaV Qjt QjE QdS QgR Qer QeL Qbv Qao Qbg.
Import Qa6 Qab Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX.
Import Qh9 Qbe Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7.
Import QcZ Qbq QsI RunInvCont Qrj QeV Qnv SiteEm Qrz.
Import QrD QrH QsP QhS QgM QqO QrS Ql1 Qqo QrL Qrf Qiq.
Import QjC Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI.
Import Ql5 Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY QGA QzX Qcm.
Import QaS QGj Qbt QbJ QDI Qdg Qct QbO QcI Qcu QfC.
Import QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk QfT.
Import QcT Qzq QfI QgF QbR QiW QCb QA8 QBp QBK.
Import Qww Qtg Qbd Qt2 QtD QeM Qan QaU Qaj QaN.
Import Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3 QdF.
Import Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai QpR.
Import Qjb QfO Qde Qfj QCl QlA QbG QBU Qfo Qfk.
Import QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz QDg.
Import QFE QpY Qse Qw3 QBn QhV QCi QCV QFi QbD QdQ.
Import Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qgg Qb1 Qmn Qeq.
Import Qce Qyg Quv Qwn Qs6 Qwt QB5 QqC QqB QyU QCO.
Import QB6 QCZ QgB QCh QcK Qt1 QyN QAF QCP QEs QkK QEN.
Import LowCells QER QES QEt QEx QiP QbA QDY QE8 QD1.
Import Qi9 QzB QFu Qau Qdb QeA QF8 QFY QE3 QFt.
Import Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn QbX Qb5 Qas Qaz.
Import Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0 Qcp Qtn Qd2 QgC.
Import Qb4 Qbk Qby Qrw QqA Qym QAp QrB QoD QBX QC5 Qem.
Import Qrc QqY QdU QdJ Qc4 QhA QeU Qx8 QdV QBj Qip QsQ.
Import QAn Qnn Qbm Qaq Qii QaT Qbb QaO Qa9 QAY QuB QBv.
Import Qar QaI QbT QF4 QfV Qfh QgL Qgu QaM Qcg Qfz QbH.
Import Qc0 Qfa QfA QaZ Qa8 QcS Qef QbI QdR QdD Qev.
Import Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH.
Import Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qhc.
Import Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 Qhv Qb2 Qhl.
Import QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi Qdm.
Import Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx QcV Qdk Qa4 Qfp.
Import Qhy Qfv QfS Qcq Qjx QfE QcA Qdw QfN QfW Qjk QgJ.
Import Qlj Qdj QtX QbN QF5 Qm8 QFA QuF QHQ QeS QmZ.
Import QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil QmH QhB.
Import QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj Ql6 Qkk.
Import QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1 QaY Qd3.
Import QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO QoN QpC.
Import QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT Qjm Qwj.
Import Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QIk QGE QGM QvP QGY QkI QF2 QGQ QHn Qmh.
Import QIw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Fixpoint has_fexc(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>has_fexc a || has_fexc b
| While _ b|Dec _ _ _ b=>has_fexc b
| DecCall _ _ f _ b=>bool_decide(f=fexc) || has_fexc b
| panLang.Call o f _=>bool_decide(f=fexc) || match o with Some(_,Some(_,(_,h)))=>has_fexc h |_=>false end
| _=>false end.



















Lemma Yl1 {F} y sh ex b(e:state 64 F)q x:lreach(Dec y sh ex b)e q x ->
(q=Dec y sh ex b /\x=e) \/exists v,eval e ex=Some v /\sh=shape_of v /\lreach b(set_var y v e)q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(v & Ev & Sh & A)].
- inversion L;subst;right;eexists;split;[eassumption|split;[first[eassumption|reflexivity]|apply lr0]].
- right;exists v;split;[exact Ev|split;[exact Sh|exact(lrs _ _ _ _ _ _ A L)]].
Qed.
Lemma Yew {F} a b(e:state 64 F)q x:lreach(Seq a b)e q x ->
(q=Seq a b /\x=e) \/lreach a e q x \/exists u,evaluate(a,e)=(None,u) /\lreach b u q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|[A|(w & Ew & A)]].
- inversion L;subst;[right;left;apply lr0|right;right;eexists;split;[eassumption|apply lr0]].
- right;left;exact(lrs _ _ _ _ _ _ A L).
- right;right;exists w;split;[exact Ew|exact(lrs _ _ _ _ _ _ A L)].
Qed.
Lemma YFo {F} g a b(e:state 64 F)q x:lreach(If g a b)e q x ->
(q=If g a b /\x=e) \/exists w,eval e g=Some(ValWord w) /\lreach(if negb(bool_decide(w=n2w 0))then a else b)e q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(w & G & A)].
- inversion L;subst;right;eexists;split;[eassumption|apply lr0].
- right;exists w;split;[exact G|exact(lrs _ _ _ _ _ _ A L)].
Qed.
Lemma Ybg4 {F} o f args(e:state 64 F)q x:lreach(panLang.Call o f args)e q x ->
(q=panLang.Call o f args /\x=e) \/exists dst tag key h body ls rt exn u sh,o=Some(dst,Some(tag,(key,h))) /\entry_call e f args body ls rt /\
evaluate(body,set_locals ls(dec_clock e))=(Some(Exception tag exn),u) /\FLOOKUP(eshapes e)tag=Some sh /\shape_of exn=sh /\
is_valid_value e Local key exn=true /\lreach h(set_var key exn(set_locals(locals e)u))q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(dst & tag & key & h & body & ls & rt & exn & u0 & sh & Eo & En & Bb & Sp & Sx & Vv & A)].
- inversion L;subst;right;do 10 eexists;split;[reflexivity|].
do 5(split;[first[eassumption|reflexivity]|]);apply lr0.
- right;exists dst,tag,key,h,body,ls,rt,exn,u0,sh;do 6(split;[assumption|]);exact(lrs _ _ _ _ _ _ A L).
Qed.
Inductive witer {F}(g:exp 64)(p:prog 64)(e:state 64 F):state 64 F->Prop:=
| wi0:witer g p e e
| wi1 w wv r u:witer g p e w ->eval w g=Some(ValWord wv) ->wv<>n2w 0 ->clock w<>0 ->evaluate(p,dec_clock w)=(r,u) ->(r=None \/r=Some Continue) ->witer g p e u.
Lemma Ygmw {F} g p(e:state 64 F)q x:lreach(While g p)e q x ->exists w,witer g p e w /\
((q=While g p /\x=w) \/exists wv,eval w g=Some(ValWord wv) /\wv<>n2w 0 /\clock w<>0 /\lreach p(dec_clock w)q x).
Proof.
induction 1 as[|p0 s q u R IH L];[exists e;split;[apply wi0|left;split;reflexivity]|].
destruct IH as(w & Wi & [[-> ->]|(wv & G & Nz & Ck & A)]).
- inversion L;subst.
+ eexists;split;[exact Wi|right;eexists;split;[eassumption|split;[eassumption|split;[eassumption|apply lr0]]]].
+ eexists;split;[eapply wi1;eassumption|left;split;reflexivity].
- exists w;split;[exact Wi|right;exists wv;split;[exact G|split;[exact Nz|split;[exact Ck|exact(lrs _ _ _ _ _ _ A L)]]]].
Qed.




Section RH.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:YoO root=true.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y5p g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaE(w_call W)YlE)(functions guestAst)=true.
Hypothesis ResA:YaoP W root start.
Hypothesis MSum:YaIt W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v.


 


 
Definition dinv(q:prog 64)(x:state 64 F):=has_fexc q=false \/exists ph,disp_ok ph q=true /\(ph=Off ->YGq base oev ocont x).






 






 


 


End RH.
End Qi8.

Module QIx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI QbD QdQ QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks.
Import Parameters.
Import QpI QF2.
Import Qrf Qmh Qiq QEt QEx.
Import QDY QHE QHD Qax Qbi QIj QiX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section PmEntry.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:YoO root=true.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y5p g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaE(w_call W)YlE)(functions guestAst)=true.
Hypothesis ResA:YaoP W root start.
Hypothesis MSum:YaIt W root start.
Hypothesis ResLA:YbjQ W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YJ p g args ->
entry_call s g args q ls rt ->forall a,low a ->YeI q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YJ p(strlit "child_message")args ->
exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ymh)u ->exists hp fp sp,YaL u hp fp sp /\YbK hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->YJ p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v.


Ltac feed H:=repeat lazymatch type of H with
| forall _:word 64,_=>fail
| forall _:funname->bool,_=>specialize(H W)
| forall _:_,_=>specialize(H ltac:(assumption))end.

 


End PmEntry.
End QIx.

Module QjK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI QbD QdQ QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks.
Import Parameters.
Import QpI QF2.
Import Qrf Qmh Qiq QEt QEx.
Import QDY QHE QHD Qax Qbi QIj QiX.
Import Qi8.
Import alignment.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import Qh7 QDh QAN QiZ QbP Qj4 Qam QcL QG QGz Qso QHR.
Import QGD QGR Qlb QiB Qf1 QbV QdE Qit QaL QnU QZ QaE.
Import Qiy Qek QaQ QaK Qa1 Qac QjF QaA QcP Qbo Qad Qae.
Import QdO Qkt QeO QfF Qay QaH QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qbv Qbg Qa6 Qhw QeT Qd6 Qjg.
Import Qbr Qi6 QjP QdX Qh9 Qbe Qmw PlacedSites QsM Qqc Qrl Qgb.
Import QoK Qa7 QcZ Qbq QsI RunInvCont Qrj Qnv SiteEm.
Import Qrz QrD QrH QsP QhS QgM QqO QrS Ql1 Qqo QrL QrM.
Import HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 CoreSites3 QpD QhF Qbc Qh1.
Import QrQ QbL Qrr Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaB.
Import QdP Qq9 Qln Qw6 Qw9 QmX QCY QGA QzX Qcm QaS.
Import QGj Qbt QbJ QDI Qdg Qct QbO QcI QfC QFX QB8.
Import QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk QfT QcT.
Import Qzq QfI QgF QbR QiW QCb QA8 QBp QBK Qww Qtg.
Import Qbd Qt2 QtD QeM Qan QaU Qaj QaN Qch Qba.
Import Qs1 Qqj Qss QbK QbY Qda Qh3 QdF Qo2 Qdv Qrv.
Import QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai QpR Qjb.
Import QfO Qde Qfj QCl QlA QbG QBU Qfo Qfk QbB QhG QaG.
Import Qg0 Qvc Qt4 QBB QcG Qlh QFz QDg QFE QpY Qse.
Import Qw3 QBn QhV QCi QCV QFi QE8 QD1 Qi9.
Import QzB QFu Qau Qdb QeA QF8 QFY QE3 QFt Qo8.
Import Qnc QzH QGh QGg Qc1 QeB Qbn QbX Qb5 Qas Qaz Qht.
Import Qbs Qe4 Qkb QaW Qgh QE9 QC0 Qcp Qtn Qd2 QgC Qb4.
Import Qbk Qby Qrw QqA Qym QAp QrB QoD QBX QC5 Qem Qrc.
Import QqY QdU QdJ Qc4 QhA QeU Qx8 QdV QBj Qip QsQ QAn.
Import Qnn Qbm Qaq Qii QaT Qbb QaO Qa9 QAY QuB QBv Qar.
Import QaI QbT QF4 QfV Qfh QgL Qgu QaM Qcg Qfz QbH Qc0.
Import Qfa QfA QaZ Qa8 QcS Qef QbI QdR QdD Qev Qco.
Import Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey.
Import QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv.
Import QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qhc Qha.
Import Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq.
Import Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT.
Import QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh.
Import Qej Qfd Qe3 Qeb Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy.
Import Qfv QfS Qcq Qjx QfE QcA Qdw QfN QfW Qjk QgJ Qlj.
Import Qdj QtX QbN QF5 Qm8 QFA QuF QHQ QeS QmZ QhP.
Import QdK Qhp QaC Qll Qio Qjs Qmf Qil QmH QhB QmY.
Import Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj Ql6 Qkk QnR.
Import Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1 QaY Qd3 QcJ.
Import Qnm Qlt Qjl Qfe Qoo Qog Qna QoO QoN QpC QoP.
Import QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6 QiC Qm1 QnI.
Import Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt.
Import Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT Qjm Qwj Qwu.
Import Qf9 Qbj Qw7 Qwa QxK QyF Qzx QIk QGE QGM.
Import QvP QGY QkI QGQ QHn QIw QIx.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Fixpoint hasc(r:funname)(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>hasc r a || hasc r b
| While _ b|Dec _ _ _ b=>hasc r b
| DecCall _ _ f _ b=>bool_decide(f=r) || hasc r b
| panLang.Call o f _=>bool_decide(f=r) || match o with Some(_,Some(_,(_,h)))=>hasc r h |_=>false end
| _=>false end.
Lemma YjqV {F} r p(s:state 64 F)q u:lchild p s q u ->hasc r q=true ->hasc r p=true.
Proof.
destruct 1;cbn[hasc];intros Hq;
first[exact Hq|rewrite Hq;reflexivity|rewrite Hq;apply orb_true_r|destruct(negb _);rewrite Hq;[reflexivity|apply orb_true_r]].
Qed.
Lemma YeH4 {F} r root(e:state 64 F)q x:lreach root e q x ->hasc r q=true ->hasc r root=true.
Proof. induction 1 as[|p s q u R IH L];[auto|intros Hq;exact(IH(YjqV r p s q u L Hq))]. Qed.
Lemma Yi0c r q args:YJ q r args ->hasc r q=true.
Proof.
intros H;destruct q;cbn[YJ]in H;try contradiction;destruct H as[-> _];cbn[hasc];
rewrite bool_decide_eq_true_2 by reflexivity;reflexivity.
Qed.
Lemma Yg5 {F} r p(e x:state 64 F)q args:lreach p e q x ->YJ q r args ->hasc r p=false ->False.
Proof. intros L Hq N;rewrite(YeH4 r p e q x L(Yi0c r q args Hq))in N;discriminate N. Qed.
Lemma Yhi {F} k sh f args b(e:state 64 F)q x:lreach(DecCall k sh f args b)e q x ->
(q=DecCall k sh f args b /\x=e) \/exists body ls rt val u,QJ.entry_call e f args body ls rt /\
evaluate(body,set_locals ls(dec_clock e))=(Some(panSem.Return val),u) /\shape_of val=sh /\shape_of val=rt /\
lreach b(set_var k val(set_locals(locals e)u))q x.
Proof.
induction 1 as[|p s q u R IH L];[left;split;reflexivity|].
destruct IH as[[-> ->]|(body & ls & rt & val & u0 & En & Bb & S1 & S2 & A)].
- inversion L;subst;right;do 5 eexists;do 4(split;[first[eassumption|reflexivity]|]);apply lr0.
- right;exists body,ls,rt,val,u0;do 4(split;[assumption|]);exact(lrs _ _ _ _ _ _ A L).
Qed.
Lemma Y35 {F}(y y':state 64 F)f args:evaluate(panLang.Call(Some(None,None))f args,y)=(None,y') ->
exists pc ls sh v u,QJ.entry_call y f args pc ls sh /\evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),u) /\
shape_of v=sh /\y'=set_locals(locals y)u.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock y=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[o u]eqn:B.
destruct o as[[| | | |v|tag exn|event]|];try discriminate E.
destruct(negb _)eqn:Sh in E;[discriminate E|];apply Bool.negb_false_iff,bool_decide_spec in Sh.
injection E as <-;exists pc,ls,sh,v,u;split;[exists vs;auto|split;[exact B|split;[first[exact Sh|exact(eq_sym Sh)]|reflexivity]]].
Qed.

Section PmFexc.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:YoO root=true.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y5p g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaE(w_call W)YlE)(functions guestAst)=true.
Hypothesis ResA:YaoP W root start.
Hypothesis MSum:YaIt W root start.
Hypothesis ResLA:YbjQ W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YJ p g args ->
QJ.entry_call s g args q ls rt ->forall a,low a ->YeI q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YJ p(strlit "child_message")args ->
exists hp fp sp,YaL s hp fp sp /\YbK hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ymh)u ->exists hp fp sp,YaL u hp fp sp /\YbK hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->YJ p(strlit "start_child")args ->
QJ.entry_call s(strlit "start_child")args pc ls sh ->Yvz s base oev ocont rec ev ->YdS(w2n rec)(globals s) ->
forall c v m,Yawt s rec c v m ->YaRY(set_locals ls(dec_clock s))m v.


Ltac feed H:=repeat lazymatch type of H with
| forall _:word 64,_=>fail
| forall _:funname->bool,_=>specialize(H W)
| forall _:_,_=>specialize(H ltac:(assumption))end.







Lemma skip_run(y:state 64 F):evaluate(panLang.Skip,y)=(None,y).
Proof. rewrite evaluate_eqn;reflexivity. Qed.
 


 


 


End PmFexc.
End QjK.

Module QIL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI QbD QdQ QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks.
Import Parameters.
Import QpI QF2.
Import Qrf Qmh Qiq QEt QEx.
Import QDY QHE QHD Qax Qbi QIj QiX QIx QE8 Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import alist.

Definition Ykaw:=strlit "process_message".
Definition YgXz f:=negb(bool_decide(f=strlit "run_frames")).
 





Definition Ykap(it:funname*(list(varname*shape)*(prog 64*shape))):bool:=
bool_decide(fst it=Ykaw) ||negb(YgXz(fst it)) ||excludes_site Yk4W YgXz(fst(snd(snd it))).




Strategy opaque[Ykap].
Local Transparent Yi.


Local Opaque Yi.






 



 



 




 
End QIL.

Module Qij.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI QbD QdQ QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks.
Import Parameters.
Import QpI QF2.
Import Qrf Qmh Qiq QEt QEx.
Import QDY QHE QHD Qax Qbi QIj QiX.
Import Qi8.
Import alignment.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import Qh7 QDh QAN QiZ QbP Qj4 Qam QcL QG QGz Qso QHR.
Import QGD QGR Qlb QiB Qf1 QbV QdE Qit QaL QnU QZ QaE.
Import Qiy Qek QaQ QaK Qa1 Qac QjF QaA QcP Qbo Qad Qae.
Import QdO Qkt QeO QfF Qay QaH QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qbv Qbg Qa6 Qhw QeT Qd6 Qjg.
Import Qbr Qi6 QjP QdX Qh9 Qbe Qmw PlacedSites QsM Qqc Qrl Qgb.
Import QoK Qa7 QcZ Qbq QsI RunInvCont Qrj Qnv SiteEm.
Import Qrz QrD QrH QsP QhS QgM QqO QrS Ql1 Qqo QrL QrM.
Import HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 CoreSites3 QpD QhF Qbc Qh1.
Import QrQ QbL Qrr Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaB.
Import QdP Qq9 Qln Qw6 Qw9 QmX QCY QGA QzX Qcm QaS.
Import QGj Qbt QbJ QDI Qdg Qct QbO QcI QfC QFX QB8.
Import QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk QfT QcT.
Import Qzq QfI QgF QbR QiW QCb QA8 QBp QBK Qww Qtg.
Import Qbd Qt2 QtD QeM Qan QaU Qaj QaN Qch Qba.
Import Qs1 Qqj Qss QbK QbY Qda Qh3 QdF Qo2 Qdv Qrv.
Import QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai QpR Qjb.
Import QfO Qde Qfj QCl QlA QbG QBU Qfo Qfk QbB QhG QaG.
Import Qg0 Qvc Qt4 QBB QcG Qlh QFz QDg QFE QpY Qse.
Import Qw3 QBn QhV QCi QCV QFi QD1 Qi9.
Import QzB QFu Qau Qdb QeA QF8 QFY QE3 QFt Qo8.
Import Qnc QzH QGh QGg Qc1 QeB Qbn QbX Qb5 Qas Qaz Qht.
Import Qbs Qe4 Qkb Qgh QE9 QC0 Qcp Qtn Qd2 QgC Qb4.
Import Qbk Qby Qrw QqA Qym QAp QrB QoD QBX QC5 Qem Qrc.
Import QqY QdU QdJ Qc4 QhA QeU Qx8 QdV QBj Qip QsQ QAn.
Import Qnn Qbm Qaq Qii QaT Qbb QaO Qa9 QAY QuB QBv Qar.
Import QaI QbT QF4 QfV Qfh QgL Qgu QaM Qcg Qfz QbH Qc0.
Import Qfa QfA QaZ Qa8 QcS Qef QbI QdR QdD Qev Qco.
Import Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey.
Import QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv.
Import QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qhc Qha.
Import Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq.
Import Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT.
Import QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh.
Import Qej Qfd Qe3 Qeb Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy.
Import Qfv QfS Qcq Qjx QfE QcA Qdw QfN QfW Qjk QgJ Qlj.
Import Qdj QtX QbN QF5 Qm8 QFA QuF QHQ QeS QmZ QhP.
Import QdK Qhp QaC Qll Qio Qjs Qmf Qil QmH QhB QmY.
Import Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj Ql6 Qkk QnR.
Import Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1 QaY Qd3 QcJ.
Import Qnm Qlt Qjl Qfe Qoo Qog Qna QoO QoN QpC QoP.
Import QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6 QiC Qm1 QnI.
Import Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt.
Import Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT Qjm Qwj Qwu.
Import Qf9 Qbj Qw7 Qwa QxK QyF Qzx QIk QGE QGM.
Import QvP QGY QkI QGQ QHn QIw QIx.
Import QjK QaW QE8 QHE.
Import QiH QH2 QIL Qkc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Local Transparent Yi.
Lemma entry_in {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->
exists ps sh,List.In(f,(ps,(b,sh)))(functions guestAst).
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[b' sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[|discriminate L];injection L as <- _ _.
exists ps,sh;unfold Yi in D;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate D];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H;exact H.
Qed.
Local Opaque Yi.
















 


Lemma lookup_body {F}(s:state 64 F)f args b ls rt ps bb sh:code s=Yi ->QJ.entry_call s f args b ls rt ->
FLOOKUP Yi f=Some(ps,(bb,sh)) ->b=bb.
Proof.
intros C(vs & _ & L & _)Lk;unfold lookup_code in L;rewrite C,Lk in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
Qed.
Lemma YiS6:exists ps,FLOOKUP Yi(strlit "frame_start")=Some(ps,(Yh guestFn_frame_start,One)).
Proof. eexists;vm_compute;reflexivity. Qed.




Lemma Yny {F}(e:state 64 F)p q u:code e=Yi ->reached p e q u ->code u=Yi.
Proof. intros C R;exact(YN _ _ C _ _ R). Qed.
End Qij.

Module QHI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh QGA QGD QGR.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QGz QzX QbU QT QN QU QbV Qa2 Qbw Qbp QdE Qit.
Import QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ.
Import Qac QjF QaA QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO.
Import Qkt QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE.
Import QdS QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab.
Import Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe.
Import Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq.
Import QsI RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH.
Import QsP QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC.
Import Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5.
Import Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY Qlb QiB Qf1.
Import Qcm QaS QGj Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu.
Import QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL.
Import Qxk QfT QcT Qzq QfI QgF QbR QiW QCb QA8.
Import QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan QaU.
Import Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG.
Import Qai QpR Qjb QfO Qde Qfj QCl QlA QbG QBU.
Import Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi QCV.
Import QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks.
Import Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5.
Import Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN.
Import QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP QbA.
Import QDY QE8 QD1 Qi9 QzB QFu Qau Qdb QeA.
Import QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB.
Import Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9.
Import QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp.
Import QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU.
Import Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb.
Import QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh QgL.
Import Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef.
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez.
Import Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO.
Import Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM.
Import QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0.
Import Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm.
Import QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA.
Import Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA.
Import QuF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 



Section Param.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable want:exp 64->exp 64->bool.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(pc:prog 64)(e:state 64 F).
Hypothesis C:code en=Yi.
Hypothesis Marks:YjK[]root=true.
Hypothesis Pure:YhO root=true.
Hypothesis No:excludes_site YlV Yl9 root=true.
Hypothesis Init:YaG low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chkw isW wreq spec inS[]want se0 en0[]pc=true.
Hypothesis Ro:okH scratchStart en0 e.
Hypothesis Rl:okLo low en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fcheckw isW wreq spec inS[]want f=true.





End Param.
End QHI.

Module QIl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh QGA QGD QGR QHI QGz.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QGz QzX QbU QT QN QU QbV Qa2 Qbw Qbp QdE Qit.
Import QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ.
Import Qac QjF QaA QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO.
Import Qkt QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE.
Import QdS QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab.
Import Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe.
Import Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq.
Import QsI RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH.
Import QsP QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC.
Import Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5.
Import Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY Qlb QiB Qf1.
Import Qcm QaS QGj Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu.
Import QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL.
Import Qxk QfT QcT Qzq QfI QgF QbR QiW QCb QA8.
Import QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan QaU.
Import Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG.
Import Qai QpR Qjb QfO Qde Qfj QCl QlA QbG QBU.
Import Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi QCV.
Import QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks.
Import Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5.
Import Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN.
Import QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP QbA.
Import QDY QE8 QD1 Qi9 QzB QFu Qau Qdb QeA.
Import QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB.
Import Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9.
Import QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp.
Import QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU.
Import Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb.
Import QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh QgL.
Import Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef.
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez.
Import Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO.
Import Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM.
Import QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0.
Import Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm.
Import QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA.
Import Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA.
Import QuF.

Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition Ykjy:list(funname*list(nat*N)):=[(strlit "p256_set_affine", [(0%nat,96)]); (strlit "p256_ec_add_affine", [(0%nat,96)]); (strlit "p256_ec_double", [(0%nat,96)]); (strlit "p256_set_infinity", [(0%nat,96)]);
(strlit "p256_ec_mul2", [(0%nat,96)]); (strlit "iso_map_g1", [(0%nat,144)]); (strlit "swu_g1", [(0%nat,144)]); (strlit "bls_pairing_exec", [(2%nat,32)]); (strlit "g2_decode", [(1%nat,288)]);
(strlit "bls_fp_decode64", [(1%nat,48)]); (strlit "g1_decode", [(1%nat,144)]); (strlit "fp12_exp_x", [(0%nat,576)]); (strlit "fp2_conj", [(0%nat,96)]); (strlit "fp12_frob", [(0%nat,576)]);
(strlit "fp12_inv", [(0%nat,576)]); (strlit "fp6_neg", [(0%nat,288)]); (strlit "fp12_conj", [(0%nat,576)]); (strlit "fp2_scale", [(0%nat,96)]); (strlit "pair_doubling_step", [(1%nat,192)]);
(strlit "fp2_mul_xi", [(0%nat,96)]); (strlit "pair_miller_loop", [(0%nat,576)]); (strlit "fp2_inv", [(0%nat,96)]); (strlit "g1_normalize", [(0%nat,96)]); (strlit "fp6_set_one", [(0%nat,96)]);
(strlit "fp12_set_one", [(0%nat,96)]); (strlit "fp2_neg", [(0%nat,96)]); (strlit "g2_neg", [(0%nat,192)]); (strlit "g2_add", [(0%nat,192)]); (strlit "g2_set_inf", [(0%nat,192)]);
(strlit "kzg_neg_scalar", [(1%nat,32)]); (strlit "fp2_set_one", [(0%nat,96)]); (strlit "g1_add", [(0%nat,144)]); (strlit "g1_double", [(0%nat,144)]);
(strlit "kzg_decompress_g1", [(1%nat,144)]); (strlit "g1_set_inf", [(0%nat,144)]); (strlit "kzg_load_g1", [(1%nat,144)]); (strlit "kzg_point_evaluation_exec", [(1%nat,31)]);
(strlit "fq12_cast", [(0%nat,800)]); (strlit "bn254_parse_g2", [(1%nat,192)]); (strlit "bn254_parse_g1", [(1%nat,96)]); (strlit "decode_account_from_leaf", [(2%nat,8)]);
(strlit "ec_to_affine", [(0%nat,96)]); (strlit "ec_double", [(0%nat,96)]); (strlit "ec_add_affine", [(0%nat,96)]); (strlit "ec_set_infinity", [(0%nat,96)]); (strlit "ec_mul2", [(0%nat,96)]);
(strlit "ec_set_affine", [(0%nat,96)]); (strlit "secp256k1_decompress_r", [(2%nat,96)]); (strlit "keccak256", [(2%nat,32)]); (strlit "process_message", [(0%nat,56)])].
Fixpoint slook(sm:list(funname*list(nat*N)))(f:funname):list(nat*N):=match sm with[]=>[] |(g,l)::r=>if bool_decide(g=f)then l else slook r f end.
Definition pspec(f:funname):list(nat*N):=slook Ykjy f.
Definition YiTh:=Eval vm_compute in call_closure 20000[] [strlit "process_message"].






 
Section Pairs.
Let stat:renv:=[].
Fixpoint spairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>spairs se env ix a ++ spairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>spairs se env ix a ++ spairs se env ix b
| While g b=>spairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>spairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>spairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>spairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[]end
| panLang.Store de dv=>[(de,dv,match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>YNq stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,YNq stat env ix de 1)]
| _=>[]end.
End Pairs.
Definition YiOs(f:funname):list(exp 64*exp 64*bool):=match FLOOKUP Yi f with
| Some(ps,(bd,_))=>spairs ps(env0 pspec f)[]bd |None=>[]end.
Definition all_pairs:=Eval vm_compute in List.concat(map YiOs YiTh).










 





 
End QIl.

Module QHb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qi9 Qdb Qhj Qe7.
Import QtI.
Import Qsi Qdc Qah QD1 QDg Qao.
Open Scope N_scope.
Import QzB Qh7 Qcw.
Import QbB Qq2 Qwl Qlb Qct Qcu Qd8 QxU QaS Qbz QrY QcG.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).


Local Opaque guestAst Yi evaluate.
Definition root_ok(root:prog 64)(mark:prog 64->bool):bool:=
excludes_site(YhI mark(Yi6 mark))(fun _=>true)root &&negb(mark root).
Lemma recover_sole_parent_at {F} root mark parent(start s:state 64 F)q:
(exists f ps rt,FLOOKUP Yi f=Some(ps,(root,rt))) ->Ypz mark parent ->root_ok root mark=true ->code start=Yi ->reached root start q s ->mark q=true ->
exists x,reached root start parent x /\child_run parent x q s.
Proof.
intros(rootName & ps & rootRt & Fn)((D & P) & Only & _ & _)Ro C At M.
unfold root_ok in Ro;apply andb_true_iff in Ro as(Initial & Off);apply negb_true_iff in Off.
destruct(Ygb mark _ _ D P root start s q C Initial Off At M)as(p & x & R & Edge & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _ C R Matched)as I.
assert(J:List.In p(YeS(Yi6 mark)QG.entry_call)).
{ unfold YeS in *;apply List.in_or_app;right;apply List.in_app_iff in I as[A|A];[exact(Yf40 _ _ _ _ _ Fn p A)|exact A]. }
rewrite Only in J;clear I;rename J into I;destruct I as[<-|[]];exists x;auto.
Qed.
Fixpoint route_root_ok(root:prog 64)(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with
|[]=>true|d::rest=>match descend d p with Some q=>root_ok root(path_mark rest mark) &&route_root_ok root rest mark q|None=>false end end.
Theorem recover_route_at {F} root ds mark body goal(start last:state 64 F):
(exists f ps rt,FLOOKUP Yi f=Some(ps,(root,rt))) ->unique_route ds mark body goal ->route_root_ok root ds mark body=true ->code start=Yi ->reached root start goal last ->
exists entry,reached root start body entry /\follows_route ds body entry goal last.
Proof.
intro Fn;revert body;induction ds as[|d rest IH];intros p H Ro C R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route route_root_ok]in H,Ro;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents & Tail);apply andb_true_iff in Ro as(Ro1 & Ro2).
destruct(IH b Tail Ro2 C R)as(u & At & Steps).
destruct(recover_sole_parent_at _ _ _ _ _ _ Fn Parents Ro1 C At(Ybmh _ _ _ _ Tail))as(s & Site & Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.



Local Opaque guestAst Yi evaluate.
End QHb.

Module Qah9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qak Qat QhI QbD QdQ QgZ QcE QY Qbp.
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv.
Import Qaa Qbw Qap Qdc QnV Qnx Qpy Qwt QB5 QbF Qax QyU QCO QB6 QCZ QgB QCh QcK Qt1 Qdr Qcw ProtectedGlobal QyN Qav QAF QeV QCP QEs QkK Qao QqC QjC QqB Qcu Qj5 QlF Qdd QkV Qs6 Qab QEN LowCells QER QES QEt Qaw QEx Qwn QiP QbA Qmc Qks.
Import Parameters.
Import QpI QF2.
Import Qrf Qmh Qiq QEt QEx.
Import QDY QHE QHD Qax Qbi.
Open Scope N_scope.

Import Q3q Qpy QCO QyU QpI QkK QZ Qap QkV.
Import alignment.
Import lemmas.
Local Opaque evaluate Yi.

 









Lemma YaMF(w:word 64):w2n(byte_align w)<=w2n w.
Proof.
unfold byte_align;rewrite w2n_align;change(w2n w/8*8<=w2n w).
pose proof(N.mul_div_le(w2n w)8 ltac:(lia));lia.
Qed.

Section Sites.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F).
Hypothesis C0:code start=Yi.
Hypothesis Dr:decls_good Yn9 root=true.
Hypothesis Gs:Yuq Yn9 start.
Hypothesis Es:YJK start.






End Sites.
End Qah9.

Module QHS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QGA QzX QbU Qah9.
Import lemmas.
Import list.
Import alist.
Import SourceSemantics.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc.
Import QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV.
Import CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz.
Import Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf.
Import Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9.
Import Qln Qw6 Qw9 QmX QCY Qav QbD QdQ Qdr QgZ QcE Qrm.
Import QnN QaP QcW Qoe Qks Qgg Qb1 Qmn Qeq Qce Qyg.
Import Quv Qwn Qs6 Qwt QB5 Qmc QqC Qcu QqB QyU QCO QB6.
Import QCZ QgB QCh QcK Qt1 QyN QAF QCP QEs QkK QEN LowCells.
Import QER QES QEt QEx QiP QbA QF2 Qmh QDY QHE QHD Qbi.
Import Q3q.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition avoids(P:word 64->Prop)(p c:N):=forall a,P a ->w2n a+8<=p \/p+c<=w2n a.


Definition okAv {F}(P:word 64->Prop)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->avoids P(w2n p)c.
Definition okGAv {F}(P:word 64->Prop)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->avoids P(w2n p)c.


















Section AvW.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Variable want:exp 64->exp 64->bool.


Section AvAct.
Context {F:Type}(H L:N)(P:word 64->Prop)(b:prog 64)(e:state 64 F).
Hypothesis PL:forall a,P a ->w2n a+8<=L.
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGAv P stat s.




End AvAct.


End AvW.
End QHS.

Module QHT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh QGA QGD QGR QHI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QGz QzX QbU QT QN QU QbV Qa2 Qbw Qbp QdE Qit.
Import QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ.
Import Qac QjF QaA QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO.
Import Qkt QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE.
Import QdS QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab.
Import Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe.
Import Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq.
Import QsI RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH.
Import QsP QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC.
Import Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5.
Import Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY Qlb QiB Qf1.
Import Qcm QaS QGj Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu.
Import QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL.
Import Qxk QfT QcT Qzq QfI QgF QbR QiW QCb QA8.
Import QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan QaU.
Import Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG.
Import Qai QpR Qjb QfO Qde Qfj QCl QlA QbG QBU.
Import Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi QCV.
Import QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks.
Import Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5.
Import Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN.
Import QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP QbA.
Import QDY QE8 QD1 Qi9 QzB QFu Qau Qdb QeA.
Import QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB.
Import Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9.
Import QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp.
Import QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU.
Import Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb.
Import QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh QgL.
Import Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef.
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez.
Import Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO.
Import Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM.
Import QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0.
Import Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm.
Import QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA.
Import Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA.
Import QuF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Section ParamF.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable wantf:funname->exp 64->exp 64->bool.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(f0:funname)(pc:prog 64)(e:state 64 F).
Inductive actf:funname->prog 64->state 64 F->prog 64->state 64 F->Prop:=
| af0 q u:lreach pc e q u ->actf f0 pc e q u
| af1 g b0 e0 p s f args bd ls rt q u:actf g b0 e0 p s ->YJ p f args ->QJ.entry_call s f args bd ls rt ->
lreach bd(set_locals ls(dec_clock s))q u ->actf f bd(set_locals ls(dec_clock s))q u.




Hypothesis C:code en=Yi.
Hypothesis Marks:YjK[]root=true.
Hypothesis Pure:YhO root=true.
Hypothesis No:excludes_site YlV Yl9 root=true.
Hypothesis Init:YaG low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chkw isW wreq spec inS[](wantf f0)se0 en0[]pc=true.
Hypothesis Ro:okH scratchStart en0 e.
Hypothesis Rl:okLo low en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fcheckw isW wreq spec inS[](wantf f)f=true.






End ParamF.
End QHT.

Module QId.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh QGA QGD QGR QHI QHT QHS.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QGz QzX QbU QT QN QU QbV Qa2 Qbw Qbp QdE Qit.
Import QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ.
Import Qac QjF QaA QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO.
Import Qkt QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE.
Import QdS QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab.
Import Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe.
Import Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq.
Import QsI RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH.
Import QsP QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC.
Import Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5.
Import Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY Qlb QiB Qf1.
Import Qcm QaS QGj Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu.
Import QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL.
Import Qxk QfT QcT Qzq QfI QgF QbR QiW QCb QA8.
Import QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan QaU.
Import Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG.
Import Qai QpR Qjb QfO Qde Qfj QCl QlA QbG QBU.
Import Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi QCV.
Import QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks.
Import Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5.
Import Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN.
Import QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP QbA.
Import QDY QE8 QD1 Qi9 QzB QFu Qau Qdb QeA.
Import QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB.
Import Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9.
Import QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp.
Import QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU.
Import Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb.
Import QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh QgL.
Import Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef.
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez.
Import Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO.
Import Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM.
Import QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0.
Import Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm.
Import QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA.
Import Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA.
Import QuF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Section AvoidF.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable wantf:funname->exp 64->exp 64->bool.
Variable stat:renv.
Variable P:word 64->Prop.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(f0:funname)(pc:prog 64)(e:state 64 F).
Hypothesis PLow:forall a,P a ->w2n a+8<=low.
Hypothesis HGall:forall q(u:state 64 F),reached pc e q u ->okG scratchStart stat u.
Hypothesis HGav:forall q(u:state 64 F),reached pc e q u ->okGAv P stat u.
Hypothesis C:code en=Yi.
Hypothesis Marks:YjK[]root=true.
Hypothesis Pure:YhO root=true.
Hypothesis No:excludes_site YlV Yl9 root=true.
Hypothesis Init:YaG low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chkw isW wreq spec inS stat(wantf f0)se0 en0[]pc=true.
Hypothesis Ro:okH scratchStart en0 e.
Hypothesis Rl:okAv P en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fcheckw isW wreq spec inS stat(wantf f)f=true.








End AvoidF.
End QId.

Module QIm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QGA QGD QGR QHI QHT QGz QIl QHS QId Qah.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QzX QbU QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL.
Import QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt.
Import QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw.
Import QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw.
Import QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI.
Import RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH QsP.
Import QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5.
Import QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy.
Import Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr.
Import Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9.
Import Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB.
Import QdP Qq9 Qln Qw6 Qw9 QmX QCY Qlb QiB Qf1 Qcm.
Import QaS QGj Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu QfC.
Import QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk.
Import QfT QcT Qzq QfI QgF QbR QiW QCb QA8 QBp.
Import QBK Qww Qtg Qbd Qt2 QtD QeM Qan QaU Qaj.
Import QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3.
Import QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai.
Import QpR Qjb QfO Qde Qfj QCl QlA QbG QBU Qfo.
Import Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz.
Import QDg QFE QpY Qav Qse Qw3 QBn QhV QCi QCV QFi.
Import QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks Qgg.
Import Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5 Qmc.
Import QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN QAF.
Import QCP QEs QkK QEN LowCells QER QES QEt QEx QiP QbA QDY.
Import QE8 QD1 Qi9 QzB QFu Qau Qdb QeA QF8.
Import QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn.
Import QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0.
Import Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp QrB.
Import QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU Qx8.
Import QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb QaO.
Import Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh QgL Qgu.
Import QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef.
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8.
Import QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO Qfs.
Import QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2.
Import Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN.
Import Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3.
Import Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC.
Import Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx.
Import QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA Qdw.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA QuF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition gstat:renv:=[(strlit "keccak_pad",136);(strlit "sha_pad",128);(strlit "rmd_tab",160);(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128);(strlit "bs",80)].
Definition YiYi:list(funname*list(nat*N)):=[(strlit "p256_set_affine", [(0%nat,96)]); (strlit "p256_ec_add_affine", [(0%nat,96)]); (strlit "p256_ec_double", [(0%nat,96)]); (strlit "p256_set_infinity", [(0%nat,96)]);
(strlit "p256_ec_mul2", [(0%nat,96)]); (strlit "iso_map_g1", [(0%nat,144)]); (strlit "swu_g1", [(0%nat,144)]); (strlit "bls_pairing_exec", [(2%nat,32)]); (strlit "g2_decode", [(1%nat,288)]);
(strlit "bls_fp_decode64", [(1%nat,48)]); (strlit "g1_decode", [(1%nat,144)]); (strlit "fp12_exp_x", [(0%nat,576)]); (strlit "fp2_conj", [(0%nat,96)]); (strlit "fp12_frob", [(0%nat,576)]);
(strlit "fp12_inv", [(0%nat,576)]); (strlit "fp6_neg", [(0%nat,288)]); (strlit "fp12_conj", [(0%nat,576)]); (strlit "fp2_scale", [(0%nat,96)]); (strlit "pair_doubling_step", [(1%nat,192)]);
(strlit "fp2_mul_xi", [(0%nat,96)]); (strlit "pair_miller_loop", [(0%nat,576)]); (strlit "fp2_inv", [(0%nat,96)]); (strlit "g1_normalize", [(0%nat,96)]); (strlit "fp6_set_one", [(0%nat,96)]);
(strlit "fp12_set_one", [(0%nat,96)]); (strlit "fp2_neg", [(0%nat,96)]); (strlit "g2_neg", [(0%nat,192)]); (strlit "g2_add", [(0%nat,192)]); (strlit "g2_set_inf", [(0%nat,192)]);
(strlit "kzg_neg_scalar", [(1%nat,32)]); (strlit "fp2_set_one", [(0%nat,96)]); (strlit "g1_add", [(0%nat,144)]); (strlit "g1_double", [(0%nat,144)]);
(strlit "kzg_decompress_g1", [(1%nat,144)]); (strlit "g1_set_inf", [(0%nat,144)]); (strlit "kzg_load_g1", [(1%nat,144)]); (strlit "kzg_point_evaluation_exec", [(1%nat,31)]);
(strlit "fq12_cast", [(0%nat,800)]); (strlit "bn254_parse_g2", [(1%nat,192)]); (strlit "bn254_parse_g1", [(1%nat,96)]); (strlit "ripemd160_block", [(0%nat,40)]);
(strlit "decode_account_from_leaf", [(2%nat,8)]); (strlit "ec_to_affine", [(0%nat,96)]); (strlit "ec_double", [(0%nat,96)]); (strlit "ec_add_affine", [(0%nat,96)]);
(strlit "ec_set_infinity", [(0%nat,96)]); (strlit "ec_mul2", [(0%nat,96)]); (strlit "ec_set_affine", [(0%nat,96)]); (strlit "secp256k1_decompress_r", [(2%nat,96)]);
(strlit "keccak256", [(2%nat,32)]); (strlit "process_message", [(0%nat,56)])].
Definition gspec(f:funname):list(nat*N):=slook YiYi f.
Section GPairs.
Let stat:=gstat.
Fixpoint gpairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>gpairs se env ix a ++ gpairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>gpairs se env ix a ++ gpairs se env ix b
| While g b=>gpairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>gpairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>gpairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>gpairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[]end
| panLang.Store de dv=>[(de,dv,match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>YNq stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,YNq stat env ix de 1)]
| _=>[]end.
End GPairs.












 









 
End QIm.

Module QID.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QGA QGD QGR QHI QHT QGz QIl QHS QId Qah QIm Qx4 Qan QxL QbY.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QzX QbU QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL.
Import QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt.
Import QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw.
Import QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw.
Import QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI.
Import RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH QsP.
Import QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5.
Import QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy.
Import Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr.
Import Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9.
Import Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB.
Import QdP Qq9 Qln Qw6 Qw9 QmX QCY Qlb QiB Qf1 Qcm.
Import QaS QGj Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu QfC.
Import QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk.
Import QfT QcT Qzq QfI QgF QbR QiW QCb QA8 QBp.
Import QBK Qww Qtg Qbd Qt2 QtD QeM Qan QaU Qaj.
Import QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3.
Import QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai.
Import QpR Qjb QfO Qde Qfj QCl QlA QbG QBU Qfo.
Import Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz.
Import QDg QFE QpY Qav Qse Qw3 QBn QhV QCi QCV QFi.
Import QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks Qgg.
Import Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5 Qmc.
Import QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN QAF.
Import QCP QEs QkK QEN LowCells QER QES QEt QEx QiP QbA QDY.
Import QE8 QD1 Qi9 QzB QFu Qau Qdb QeA QF8.
Import QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn.
Import QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0.
Import Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp QrB.
Import QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU Qx8.
Import QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb QaO.
Import Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh QgL Qgu.
Import QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef.
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8.
Import QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO Qfs.
Import QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2.
Import Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN.
Import Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3.
Import Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC.
Import Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx.
Import QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA Qdw.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA QuF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition kstat:renv:=[(strlit "keccak_pad",136);(strlit "sha_pad",128);(strlit "bs",80)].




Section KPairs.
Let stat:=kstat.
Fixpoint kpairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>kpairs se env ix a ++ kpairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>kpairs se env ix a ++ kpairs se env ix b
| While g b=>kpairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>kpairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>kpairs((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>kpairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[]end
| panLang.Store de dv=>[(de,dv,match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>YNq stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,YNq stat env ix de 1)]
| _=>[]end.
End KPairs.












 









 



 
End QID.

Module QIE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QGA QzX QbU Qah9 QHS QHT QId QhP QbL.
Import lemmas.
Import list.
Import alist.
Import SourceSemantics.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc.
Import QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV.
Import CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz.
Import Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf.
Import Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9.
Import Qln Qw6 Qw9 QmX QCY Qav QbD QdQ Qdr QgZ QcE Qrm.
Import QnN QaP QcW Qoe Qks Qgg Qb1 Qmn Qeq Qce Qyg.
Import Quv Qwn Qs6 Qwt QB5 Qmc QqC Qcu QqB QyU QCO QB6.
Import QCZ QgB QCh QcK Qt1 QyN QAF QCP QEs QkK QEN LowCells.
Import QER QES QEt QEx QiP QbA QF2 Qmh QDY QHE QHD Qbi.
Import Q3q.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition cbdc3(y:varname)(f:funname)(args:list(exp 64))(env:renv):renv:=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc")||bool_decide(f=strlit "scratch_alloc")then match args with[a]=>match cval a with Some w=>(y,w2n w)::e' |None=>e' end |_=>e' end else e'.




Section W.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Variable want:exp 64->exp 64->bool.
Fixpoint chks(se:senv)(env ix:renv)(p:prog 64):bool:=match p with
| Seq a b=>chks se env ix a && chks se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>chks se env ix a && chks se env ix b
| While g b=>chks se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>chks((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>callok isW wreq spec inS stat env ix f args && chks((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>callok isW wreq spec inS stat env ix f args && match o with Some(_,Some(_,(key,h)))=>chks(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>true end
| panLang.Store de dv=>if want de dv then match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>YNq stat env ix de(8*n) |None=>false end end else true
| StoreByte de dv=>if want de dv then YNq stat env ix de 1 else true
| _=>true end.
Definition fchecks(f:funname):bool:=match FLOOKUP Yi f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && chks ps(env0 spec f)[]bd |None=>false end.









Section AvAct.
Context {F:Type}(H L:N)(P:word 64->Prop)(b:prog 64)(e:state 64 F).
Hypothesis PL:forall a,P a ->w2n a+8<=L.
Hypothesis PLs:forall a,P a ->w2n a+8<=scratchStart.
Hypothesis HE:scratchEnd<=H.
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis HSc:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "scratch_alloc")args tl)s ->
exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp /\w2n fp<=w2n sp /\w2n sp<=scratchEnd.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HGl:forall p(s:state 64 F),lreach b e p s ->okGAv P stat s.




End AvAct.



End W.
End QIE.

Module QIM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh QGA QGD QGR QHI QHT QHS QId QIE.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QGz QzX QbU QT QN QU QbV Qa2 Qbw Qbp QdE Qit.
Import QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ.
Import Qac QjF QaA QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO.
Import Qkt QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE.
Import QdS QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab.
Import Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe.
Import Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq.
Import QsI RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH.
Import QsP QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC.
Import Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5.
Import Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY Qlb QiB Qf1.
Import Qcm QaS QGj Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu.
Import QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL.
Import Qxk QfT QcT Qzq QfI QgF QbR QiW QCb QA8.
Import QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan QaU.
Import Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG.
Import Qai QpR Qjb QfO Qde Qfj QCl QlA QbG QBU.
Import Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi QCV.
Import QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks.
Import Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5.
Import Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN.
Import QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP QbA.
Import QDY QE8 QD1 Qi9 QzB QFu Qau Qdb QeA.
Import QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB.
Import Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9.
Import QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp.
Import QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU.
Import Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb.
Import QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh QgL.
Import Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef.
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez.
Import Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO.
Import Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM.
Import QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0.
Import Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm.
Import QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA.
Import Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA.
Import QuF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Section ScratchF.
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable wantf:funname->exp 64->exp 64->bool.
Variable stat:renv.
Variable P:word 64->Prop.
Let isW(_:funname):=false.
Let wreq(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.
Context {F:Type}(root:prog 64)(en:state 64 F)(low:N)(f0:funname)(pc:prog 64)(e:state 64 F).
Hypothesis PLow:forall a,P a ->w2n a+8<=low.
Hypothesis PLs:forall a,P a ->w2n a+8<=scratchStart.
Hypothesis HSall:forall y sh args tl(s:state 64 F),reached pc e(DecCall y sh(strlit "scratch_alloc")args tl)s ->
exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp /\w2n fp<=w2n sp /\w2n sp<=scratchEnd.
Hypothesis HGall:forall q(u:state 64 F),reached pc e q u ->okG scratchEnd stat u.
Hypothesis HGav:forall q(u:state 64 F),reached pc e q u ->okGAv P stat u.
Hypothesis C:code en=Yi.
Hypothesis Marks:YjK[]root=true.
Hypothesis Pure:YhO root=true.
Hypothesis No:excludes_site YlV Yl9 root=true.
Hypothesis Init:YaG low(globals en).
Hypothesis Entry:reached root en pc e.
Variable se0:senv.
Variable en0:renv.
Hypothesis Root:chks isW wreq spec inS stat(wantf f0)se0 en0[]pc=true.
Hypothesis Ro:okH scratchEnd en0 e.
Hypothesis Rl:okAv P en0 e.
Hypothesis Rs:sok se0 e.
Hypothesis Fall:forall f,inS f=true ->fchecks isW wreq spec inS stat(wantf f)f=true.






End ScratchF.
End QIM.

Module QIN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QGA QGD QGR QHI QHT QGz QIl QHS QId Qah QIm Qx4 Qan QxL QbY QID QIE QIM.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QzX QbU QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL.
Import QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt.
Import QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw.
Import QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw.
Import QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI.
Import RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH QsP.
Import QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5.
Import QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy.
Import Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr.
Import Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9.
Import Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB.
Import QdP Qq9 Qln Qw6 Qw9 QmX QCY Qlb QiB Qf1 Qcm.
Import QaS QGj Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu QfC.
Import QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk.
Import QfT QcT Qzq QfI QgF QbR QiW QCb QA8 QBp.
Import QBK Qww Qtg Qbd Qt2 QtD QeM Qan QaU Qaj.
Import QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3.
Import QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai.
Import QpR Qjb QfO Qde Qfj QCl QlA QbG QBU Qfo.
Import Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz.
Import QDg QFE QpY Qav Qse Qw3 QBn QhV QCi QCV QFi.
Import QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks Qgg.
Import Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5 Qmc.
Import QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN QAF.
Import QCP QEs QkK QEN LowCells QER QES QEt QEx QiP QbA QDY.
Import QE8 QD1 Qi9 QzB QFu Qau Qdb QeA QF8.
Import QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn.
Import QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0.
Import Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp QrB.
Import QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU Qx8.
Import QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb QaO.
Import Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh QgL Qgu.
Import QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef.
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8.
Import QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO Qfs.
Import QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2.
Import Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN.
Import Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3.
Import Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC.
Import Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx.
Import QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA Qdw.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA QuF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 




Section SPairs.
Let stat:=kstat.
Fixpoint spairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>spairs se env ix a ++ spairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>spairs se env ix a ++ spairs se env ix b
| While g b=>spairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>spairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>spairs((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>spairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[]end
| panLang.Store de dv=>[(de,dv,match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>YNq stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,YNq stat env ix de 1)]
| _=>[]end.
End SPairs.

















 
End QIN.

Module QJb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Fixpoint hasst(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>hasst a || hasst b
| While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>hasst b
| panLang.Call o _ _=>match o with Some(_,Some(_,(_,h)))=>hasst h |_=>false end
| panLang.Store de _=>match gform de with Some(g,_)=>bool_decide(g=cck) |None=>false end
| _=>false end.
End QJb.

Module QdoK.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qpj QAN Qh7 Qah Qd1 Qbv Qag Qbr Qao QJ Qaf QN QT QbY QaS Qae Qad QeV QaV.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yapl {F}(s:state 64 F)key span:Prop:=
forall ptr,FLOOKUP(globals s)key=Some(ValWord ptr) ->w2n ptr+span<=w2n Yy.

Definition YdZe key span(p:prog 64):bool:=
keeps_key key(sallow key)p ||
match gapat p with
|Some(g,Const size)=>bool_decide(g=key) && bool_decide(size=n2w span)
|_=>false
end.

Local Lemma Yfav {F}(s t:state 64 F)key span:
FLOOKUP(globals t)key=FLOOKUP(globals s)key ->
Yapl s key span ->Yapl t key span.
Proof. unfold Yapl;intros ->;exact(fun H=>H). Qed.

Local Lemma allocated_statement_has_no_return {F}(s t:state 64 F)key span value:
evaluate(Yk2 key span,s)<>(Some(panSem.Return value),t).
Proof.
intro Run;unfold Yk2 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[out|]z]in Run;[destruct out|];try discriminate Run.
destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);discriminate Run.
Qed.

Theorem YkRb {F}(s t:state 64 F)key span p ret:
In(key,span)statT ->span<dimword 64 ->
code s=Yi ->Yapl s key span ->
YeM(YdZe key span)(sallow key)p=true ->
(forall en,reached p s(Yk2 key span)en ->YaG 0(globals en)) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
Yapl t key span.
Proof.
intros Member Narrow Code Before Check Heaps Run.
assert(Same:forall(x y:state 64 F),Yx y=Yx x ->
Yapl x key span ->Yapl y key span).
{ intros x y Eq;apply Yfav.
rewrite(f_equal snd Eq:globals y=globals x);reflexivity. }
pose proof(YFC key span Member)as Closed.
refine(YxF p s(fun st=>Yapl st key span)Same
(YdZe key span)(sallow key)_ _ p Check s _ t(reached_root _ _)Before Run Logic.I).
- intros q Leaf x o y At Room Execute Flow.
pose proof(YN _ _ Code _ _ At)as C.
unfold YdZe in Leaf;apply orb_true_iff in Leaf as[SameKey|Install].
+ refine(Yfav x y key span _ Room).
exact(Yao _ _ Closed(q,x)C SameKey _ _ Execute).
+ destruct(gapat q)as[[g arg]|]eqn:Allocation;[|discriminate Install].
destruct arg;try discriminate Install.
apply andb_true_iff in Install as(Name & Size);apply bool_decide_spec in Name,Size.
subst g w;pose proof(Yf2R q key(Const(n2w span))Allocation)as ->.
destruct o as[[| | | |value|tag exc|evt]|];cbn[YaU QaV.Yaf]in Flow;try contradiction.
* exact(False_rect _(allocated_statement_has_no_return x y key span value Execute)).
* subst tag;exfalso.
exact(Yjh(Yk2 key span,x)C
ltac:(vm_compute;reflexivity)_ _ Execute exc eq_refl).
* destruct(Heaps x At)as(hp & Heap & _ & Limit).
destruct(Yr6 x y key span hp C Heap Limit Narrow Execute)
as(Grow & Max & _ & Globals).
intros addr Binding;rewrite Globals,FLOOKUP_UPDATE in Binding.
destruct(decide(key=key));[injection Binding as <-;lia|congruence].
- intros q f args Allowed Here x b ls sh o y At Room Enter Execute _.
destruct Enter as(vs & _ & Lookup & _).
pose proof(YN _ _ Code _ _ At)as C.
assert(Callee:keeps_key key(sallow key)b=true).
{ unfold lookup_code in Lookup;rewrite C in Lookup.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:Decl;[|discriminate Lookup].
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(YbJG key(sallow key)f ps body rt Closed Decl Allowed). }
refine(Yfav x y key span _ Room).
exact(Yao _ _ Closed(b,set_locals ls(dec_clock x))C Callee _ _ Execute).
Qed.
End QdoK.

Module QIF.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdoK Qpj QAN Qh7 Qah Qd1 Qbv Qax Qct Qcu Qlb QbO QfC Qf1 Qao QaS QJ Qaf QN QT QbY Qjv Qwm Qs0 QbP Qaw Qae QQ Qav Qam.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition YhaP(p:prog 64):bool:=
match gapat p with Some _=>true|None=>false end.

Local Example static_allocation_closed:
forallb(YaE YhaP writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition Yfas key span(p:prog 64):bool:=
YjK[]p && YhO p && excludes_site YlV Yl9 p &&
YeM(YdZe key span)(sallow key)p.

Local Lemma Ylkq {F}(s t:state 64 F)key span p ret:
In(key,span)statT ->span<dimword 64 ->
code s=Yi ->YaG 0(globals s) ->Yapl s key span ->
Yfas key span p=true ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
Yapl t key span.
Proof.
intros Member Narrow Code Heap Room Check Run.
unfold Yfas in Check;repeat rewrite andb_true_iff in Check.
destruct Check as(((Marks & Pure) & NoInit) & Body).
refine(YkRb s t key span p ret Member Narrow Code Room Body _ Run).
intros en At.
assert(NoReset:forall q x args,reached p s q x ->YJ q(strlit "mem_init")args ->False).
{ intros q x args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
refine(Ym0 p s 0 Code NoReset YhaP static_allocation_closed
Marks Pure Heap(Yk2 key span)en At _).
vm_compute;reflexivity.
Qed.

Local Definition YdY7:=List.map strlit
["sha256_init";"keccak_init";"ssz_init";"mpt_init";"u256_ws_init";"secp256k1_init";
"bn254_init";"bls_precompiles_init";"ripemd160_init";"blake2_init";"header_init";
"evm_init";"fork_init"].

Local Definition YdaB name:prog 64:=panLang.Call(Some(None,None))name[].
Local Definition YdY5(names:list funname):prog 64:=
List.fold_right(fun name tail=>Seq(YdaB name)tail)panLang.Skip names.

Local Example startup_call_shape:Ycnf=YdY5 YdY7.
Proof. reflexivity. Qed.

Local Definition YdmL key span f:bool:=
sallow key f ||
match FLOOKUP Yi f with
|Some(_, (body,_))=>Yfas key span body
|None=>false
end.

Local Transparent Yi.
Local Example startup_names_checked:
forallb(fun item=>
(snd item <? dimword 64) &&
forallb(YdmL(fst item)(snd item))YdY7)statT=true /\
forallb(fun f=>arena_check Yye(YdaB f))YdY7=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque Yi.

Local Lemma YljG {F}(s t:state 64 F)key span f:
In(key,span)statT ->span<dimword 64 ->
mapped s ->Y7 s ->Yapl s key span ->
YdmL key span f=true ->
evaluate(YdaB f,s)=(None,t) ->
Yapl t key span.
Proof.
intros Member Narrow Map Arena Room Check Run.
destruct(YbI _ _ _ _ _ Run Logic.I)
as(args & body & ls & sh & ret & mid & _ & Lookup & Body & _ & ->).
change(Yapl mid key span).
rewrite(proj1 Map)in Lookup;unfold lookup_code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[pc rt]]|]eqn:Decl;[|discriminate Lookup].
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
unfold YdmL in Check;apply orb_true_iff in Check as[Safe|Init].
- assert(Keep:keeps_key key(sallow key)pc=true)
by exact(YbJG key(sallow key)f ps pc rt(YFC key span Member)Decl Safe).
pose proof(Yao _ _(YFC key span Member)
(pc,set_locals ls(dec_clock s))(proj1 Map)Keep _ _ Body)as Key.
unfold Yapl in *;now rewrite Key.
- rewrite Decl in Init.
destruct Arena as(hp & fp & sp & Ptr & (_ & Limit & _)).
refine(Ylkq(set_locals ls(dec_clock s))mid key span pc ret
Member Narrow(proj1 Map)_ Room Init Body).
exists hp;split;[exact(proj1 Ptr)|split;[apply N.le_0_l|exact Limit]].
Qed.

Local Lemma YljO {F}(s t:state 64 F)key span fs:
In(key,span)statT ->span<dimword 64 ->mapped s ->Y7 s ->
Yapl s key span ->
forallb(YdmL key span)fs=true ->
forallb(fun f=>arena_check Yye(YdaB f))fs=true ->
evaluate(YdY5 fs,s)=(None,t) ->
Yapl t key span.
Proof.
intros Member Narrow;revert s t;induction fs as[|f fs IH];intros s t Map Arena Room Check Arenas Run.
- cbn[YdY5 List.fold_right]in Run;rewrite evaluate_eqn in Run;injection Run as <-;exact Room.
- cbn[YdY5 List.fold_right]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(YdaB f,s))as[[exit|]mid]eqn:First;[discriminate Run|].
cbn[forallb]in Check,Arenas;apply andb_true_iff in Check as(Head & Rest);
apply andb_true_iff in Arenas as(A & As).
apply(IH mid t).
+ exact(YP _ _ _ _ First Map).
+ exact(YvL Yye YHz _ A s mid None Map Arena First Logic.I).
+ exact(YljG s mid key span f Member Narrow Map Arena Room Head First).
+ exact Rest.
+ exact As.
+ exact Run.
Qed.

Theorem YgW9 {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->okG(w2n Yy)statT s ->
evaluate(Yfal,s)=(None,t) ->
okG(w2n Yy)statT t.
Proof.
intros Map Base Room Run key span ptr Member Key.
change(evaluate(Seq Yf2 Ycnf,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yf2,s))as[[exit|]mid]eqn:First;[discriminate Run|].
pose proof(Yyi s mid Map Base First)as Arena.
pose proof(YP _ _ _ _ First Map)as M.
pose proof(proj1(forallb_forall _ _)(proj1 startup_names_checked)(key,span)Member)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(Narrow & Checked);apply N.ltb_lt in Narrow.
assert(Keeps:keeps_key key(sallow key)Yf2=true).
{ clear - Member;change(In(key,span)statT)in Member.
cbv[statT In]in Member;repeat destruct Member as[Eq|Member];try contradiction;
injection Eq as <- <-;vm_compute;reflexivity. }
assert(Old:Yapl mid key span).
{ unfold Yapl;rewrite(Yao _ _(YFC key span Member)
(Yf2,s)(proj1 Map)Keeps _ _ First).
intros a Binding;exact(Room key span a Member Binding). }
rewrite startup_call_shape in Run.
exact(YljO mid t key span YdY7 Member Narrow M Arena Old
Checked(proj2 startup_names_checked)Run ptr Key).
Qed.
End QIF.

Module Qnp.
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
Import QIF Qpj Qh7 QpR QiM QG QhZ Qwm Qau QoM Qax Qbi QJ Qaf Qao QN QT QQ Qab Qae Qaj Qx4 QxL Qjr Qjv.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YaYa:=List.map strlit
["pre_ecrecover";"pre_sha256";"pre_ripemd160";"pre_identity";"pre_modexp";
"pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_alt_bn128_pairing_check";
"pre_blake2f";"pre_kzg_point_evaluation";"pre_bls_g1_add";"pre_bls_g1_msm";
"pre_bls_g2_add";"pre_bls_g2_msm";"pre_bls_pairing";"pre_bls_map_fp_to_g1";
"pre_bls_map_fp2_to_g2";"pre_p256verify"].

Definition Yoh f:bool:=
List.existsb(fun n=>bool_decide(f=n))YaYa.

Definition YKP(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>Yoh f|_=>false end.

Example portable_precompiles_after_startup:
forallb(YaE YKP YN5)(functions guestAst)=true /\
init_spine YKP YN5 14 YoD=true /\
root_keeps YBU=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example precompile_rooms_declared_zero:
forallb(fun item=>
declared_literal(fst item)(n2w 0)false guestAst && (snd item<=?w2n Yy))statT=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YfMu {F}(s t:state 64 F):
evaluate_decls s guestAst=Some t ->okG(w2n Yy)statT t.
Proof.
intros Decls key span ptr Member Binding.
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(Zero & Fits);apply N.leb_le in Fits.
pose proof(Ybqb key(n2w 0)guestAst s t false
(fun Bad=>False_rect _(Bool.diff_false_true Bad))Decls Zero)as Init.
rewrite Init in Binding;injection Binding as <-.
change(w2n(n2w 0:word 64))with 0;lia.
Qed.

Local Example portable_precompiles_after_sha:
init_spine YKP YN5 2 YoD=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma YksC {F}(en s:state 64 F)p:
mapped en ->base_addr en=n2w sourceBase ->
YKP p=true ->reached YoD en p s ->
YIS s YNx YPS.
Proof.
intros Map Base Mark Visit.
destruct(YahO YKP YN5 2 YoD en p s
(proj1 portable_precompiles_after_startup)(proj1 Map)portable_precompiles_after_sha Mark Visit)
as(ready & Boot & At).
change(evaluate(Seq Yf2(Seq Ymg panLang.Skip),en)=(None,ready))in Boot.
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(Yf2,en))as[[exit|]mid]eqn:Mem;[discriminate Boot|].
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(Ymg,mid))as[[exit|]after]eqn:Sha;[discriminate Boot|].
rewrite evaluate_eqn in Boot;injection Boot as <-.
exact(YfZl en mid after Map Base Mem Sha p s At).
Qed.

Local Transparent Yi.
Theorem Ybgf input ctxt s0 k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p s ->
YKP p=true ->
mapped s /\okG(w2n Yy)statT s /\YIS s YNx YPS.
Proof.
intros D Site Mark.
set(start:=set_clock k s0)in *.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
pose proof(YfMu _ _ D)as Init.
split;[exact(path_mapped _ _ _ _ M Site)|].
destruct(Ya5 _ _ _ _ Site)as[(<- & <-)|(body & main & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & Lookup & Time);unfold lookup_code in Lookup;
rewrite(proj1 M),entry_declaration in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]
end.
destruct portable_precompiles_after_startup as(Closed & Scan & Safe).
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in * end.
destruct(YahO YKP YN5 14 YoD main p s
Closed(proj1 M)Scan Mark Within)as(ready & Boot & At).
pose proof(YgW9 main ready M Base Init Boot)as Rooms.
pose proof(YP _ _ _ _ Boot(M:mapped main))as Ready.
split.
- exact(okG_reached(w2n Yy)YBU ready(proj1 Ready)Safe Rooms p s At).
- exact(YksC main s p M Base Mark Within).
Qed.
End Qnp.

Module QGS.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qnp Qhn Qax Qct Qcu Qlb QbO QfC Qf1 Qao QaS QJ Qaf QN QT Qae Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition Yfpw(p:prog 64):bool:=
match p with DecCall _ _ name _ _=>bool_decide(name=strlit "alloc")|_=>false end.

Local Example alloc_call_observer_closed:
forallb(YaE Yfpw writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition YgE1 f:bool:=
let p:=Qhn.bodyof f in
YjK[]p && YhO p && excludes_site YlV Yl9 p.

Local Transparent Yi.
Local Example precompile_heap_checks:forallb YgE1 YaYa=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Theorem Ycxp {F}(en s:state 64 F)f low y sh args tail:
Yoh f=true ->code en=Yi ->YaG low(globals en) ->
reached(Qhn.bodyof f)en(DecCall y sh(strlit "alloc")args tail)s ->
exists hp,Yo s hp /\low<=w2n hp<=scratchStart.
Proof.
intros Name Code Init At.
unfold Yoh in Name;apply existsb_exists in Name as(g & In & Same).
apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)precompile_heap_checks f In)as Check.
unfold YgE1 in Check;repeat rewrite andb_true_iff in Check.
destruct Check as((Marks & Pure) & NoInit).
assert(NoReset:forall p z a,reached(Qhn.bodyof f)en p z ->
YJ p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(Ym0(Qhn.bodyof f)en low Code NoReset Yfpw alloc_call_observer_closed
Marks Pure Init(DecCall y sh(strlit "alloc")args tail)s At eq_refl).
Qed.
End QGS.

Module QHp.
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
Import Qnp Qf1 QGS Qct Qcu Qlb Qax QaM Qaa QJ Qao QG Qau QQ QN Qae Qad Qan Qjr QcS QbY QpR Qbi Qjv QfC QoM Qaj QaS.

Open Scope N_scope.
Local Opaque evaluate.

Local Example precompiles_after_heap_start:
init_spine YKP YN5 3 YoD=true.
Proof. vm_compute;reflexivity. Qed.

Local Example precompile_heap_observer:
forallb(YaE YKP writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque guestAst.

Local Lemma YkQ6 {F}(en t:state 64 F):
evaluate(Seq Yf2(Seq Ymg(Seq YmB panLang.Skip)),en)=(None,t) ->
exists after_mem after_sha,
evaluate(Yf2,en)=(None,after_mem) /\
evaluate(Ymg,after_mem)=(None,after_sha) /\
evaluate(YmB,after_sha)=(None,t).
Proof.
intro Boot.
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(Yf2,en))as[[flow|]after_mem]eqn:Mem;[discriminate Boot|].
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(Ymg,after_mem))as[[flow|]after_sha]eqn:Sha;[discriminate Boot|].
rewrite evaluate_eqn in Boot;cbn[evaluate_body]in Boot;rewrite fix_clock_evaluate in Boot.
destruct(evaluate(YmB,after_sha))as[[flow|]after_sponge]eqn:Sponge;[discriminate Boot|].
rewrite evaluate_eqn in Boot;injection Boot as <-.
exists after_mem,after_sha;exact(conj eq_refl(conj Sha Sponge)).
Qed.

Theorem Ya5h input ctxt initial k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)p s ->
YKP p=true ->
YaG(w2n YF)(globals s) /\
YbY s Yc3 Yc2 YF.
Proof.
intros Decls Visit Check.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ Decls).
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body & used & Edge & Within)];[discriminate Check|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(values & Args & Lookup & Time);unfold lookup_code in Lookup;
rewrite(proj1 Map),entry_declaration in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]
end.
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in * end.
destruct(YahO YKP YN5 3 YoD main p s
(proj1 portable_precompiles_after_startup)(proj1 Map)precompiles_after_heap_start Check Within)
as(ready & Boot & At).
change(evaluate(Seq Yf2(Seq Ymg(Seq YmB panLang.Skip)),main)=(None,ready))in Boot.
destruct(YkQ6 main ready Boot)as(after_mem & after_sha & Mem & Sha & Sponge).
pose proof(Y8z main after_mem after_sha ready Map Base Mem Sha Sponge)as Floor.
split;[|exact(Yaaj main after_mem after_sha ready Map Base Mem Sha Sponge p s At)].
pose proof(evaluate_code_invariant _ _ _ _ Boot)as Code;change(code ready=code start)in Code;rewrite(proj1 Map)in Code.
destruct permanent_sponge_checks as(Closed & NoInit & Marks & Pure).
refine(Ym0 YC9 ready(w2n YF)Code _
YKP precompile_heap_observer Marks Pure Floor p s At Check).
intros q u args Route Here.
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Route)as Excluded.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Excluded.
Qed.

Corollary Yjdv input ctxt initial k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)p s ->
YKP p=true ->
YaG(w2n YF)(globals s).
Proof.
intros Decls Visit Mark.
exact(proj1(Ya5h input ctxt initial k p s Decls Visit Mark)).
Qed.
End QHp.

Module QI2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QGA QGD QGR QHI QHT QGz QIl QHS QId Qah QIm Qx4 Qan QxL QbY QID QIE QIM.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QzX QbU QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL.
Import QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt.
Import QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw.
Import QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw.
Import QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI.
Import RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH QsP.
Import QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5.
Import QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy.
Import Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr.
Import Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9.
Import Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB.
Import QdP Qq9 Qln Qw6 Qw9 QmX QCY Qlb QiB Qf1 Qcm.
Import QaS QGj Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu QfC.
Import QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk.
Import QfT QcT Qzq QfI QgF QbR QiW QCb QA8 QBp.
Import QBK Qww Qtg Qbd Qt2 QtD QeM Qan QaU Qaj.
Import QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3.
Import QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai.
Import QpR Qjb QfO Qde Qfj QCl QlA QbG QBU Qfo.
Import Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz.
Import QDg QFE QpY Qav Qse Qw3 QBn QhV QCi QCV QFi.
Import QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks Qgg.
Import Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5 Qmc.
Import QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN QAF.
Import QCP QEs QkK QEN LowCells QER QES QEt QEx QiP QbA QDY.
Import QE8 QD1 Qi9 QzB QFu Qau Qdb QeA QF8.
Import QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn.
Import QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0.
Import Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp QrB.
Import QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU Qx8.
Import QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb QaO.
Import Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh QgL Qgu.
Import QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef.
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8.
Import QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO Qfs.
Import QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2.
Import Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN.
Import Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3.
Import Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC.
Import Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx.
Import QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA Qdw.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA QuF.
Import extra.
Import finite_map alist.
Import QIN Qnp QHp Qjr QGS Qjv QoM QIF Qpj QiM QhZ Qwm.
Import Ql9 QbP QtR QnW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition hstat:renv:=kstat++[(strlit "keccak_st",200);(strlit "sha_st",64)].




Section HPairs.
Let stat:=hstat.
Fixpoint hpairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>hpairs se env ix a ++ hpairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>hpairs se env ix a ++ hpairs se env ix b
| While g b=>hpairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>hpairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>hpairs((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>hpairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[]end
| panLang.Store de dv=>[(de,dv,match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>YNq stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,YNq stat env ix de 1)]
| _=>[]end.
End HPairs.


















 
End QI2.

Module Qny.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import QH3 Qr5 QHh Qcr Qpj.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa QdO.
Import Qkt QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE.
Import QdS QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab.
Import Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe.
Import Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq.
Import QsI RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH.
Import QsP QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC.
Import Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5.
Import Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY Qh7 QAN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition YilS:=Yh guestFn_digits_divmod.






Lemma YaLV:forallb(Qah.entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true.
Proof. exact(YFC _ 640(or_introl eq_refl)). Qed.
 


 
End Qny.

Module QJc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import QH3 Qr5 QHh Qcr Qpj.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa QdO.
Import Qkt QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE.
Import QdS QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab.
Import Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe.
Import Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq.
Import QsI RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH.
Import QsP QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC.
Import Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5.
Import Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY Qh7 QAN.
Import Qny Qi8 QjK QGq QGd QFD QEL Qx7 QFS QZ QEN.
Import asm.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import extra.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import QDh QiZ QbP Qj4 Qmc Qks Qav QcL QG QGz Qso QHR.
Import QGD QGR Qlb QiB Qf1 QGA QzX Qcm QaS QGj Qbt.
Import QbJ QDI Qdg Qct QbO QcI Qcu QfC QFX QB8 QFw.
Import QFH Qwf Qdy QFM QGi Qxf QvL Qxk QfT QcT Qzq.
Import QfI QgF QbR QiW QCb QA8 QBp QBK Qww Qtg Qbd.
Import Qt2 QtD QeM Qan QaU Qaj QaN Qch Qba Qs1.
Import Qbi Qqj Qss QbK QbY Qda Qh3 QdF Qo2 Qdv Qrv.
Import QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai QpR Qjb.
Import QfO Qde Qfj QCl QlA QbG QBU Qfo Qfk QbB QhG QaG.
Import Qg0 Qvc Qt4 QBB QcG Qlh QFz QDg QFE QpY Qse.
Import Qw3 QBn QhV QCi QCV QFi QbD QdQ Qdr QgZ QcE.
Import Qrm QnN QaP QcW Qoe Qgg Qb1 Qmn Qeq Qce Qyg.
Import Quv Qwn Qs6 Qwt QB5 QqC QqB QyU QCO QB6 QCZ QgB.
Import QCh QcK Qt1 QyN QAF QCP QEs QkK LowCells QER QES QEt.
Import QEx QiP QbA QDY QE8 QD1 Qi9 QzB QFu.
Import Qau Qdb QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh.
Import QGg Qc1 QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb.
Import QaW Qgh QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw.
Import QqA Qym QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ.
Import Qc4 QhA QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq.
Import Qii QaT Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4.
Import QfV Qfh QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ.
Import Qa8 QcS Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY.
Import Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci.
Import Qd5 Qhh Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG.
Import Qhu Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3.
Import Qeb Qfy QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq.
Import Qjx QfE QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN.
Import QF5 Qm8 QFA QuF QHQ QeS QmZ QhP QdK Qhp.
Import QaC Qll Qio Qjs Qmf Qil QmH QhB QmY Qlp Qkn QkC.
Import QeI Qb3 Qh2 QeK Qhj Ql6 Qkk QnR Qmg QaJ Qfx.
Import Qdz Qm0 QaF QoA Qo1 QaY Qd3 QcJ Qnm Qlt Qjl.
Import Qfe Qoo Qog Qna QoO QoN QpC QoP QoV QoR QiQ.
Import Qpm Qoz QlP Qe5 QoS Qn6 QiC Qm1 QnI Qpe Qoh Qlu.
Import QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt Qm2 Qjr Qjv.
Import Ql9 QkR Qk0 Qou QxI QnT Qjm Qwj Qwu Qf9 Qbj.
Import Qw7 Qwa QxK QyF Qzx QIk QGE QGM QvP QGY QkI.
Import QF2 QGQ QHn Qmh QIw QHE QHD QIj QiX QIx QtR QnW.
Import QrR QnH Qe7 Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ.
Import QmR QxH Qoy QAq QEG QHC QH9 Qu8 QvO.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 








Definition lv(k:string.string):exp 64:=Var Local(strlit k).
















Lemma one_nonzero:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false.
Proof. apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H. Qed.
Ltac hwchain:=unfold Ya;cbn[set_var set_locals locals];repeat(rewrite upd_ne by discriminate);first[apply upd_eq|assumption].
End QJc.

Module QJd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Lemma YilT:exists ps,FLOOKUP Yi(strlit "digits_divmod")=Some(ps,(YilS,Comb[One;One;One;One])).
Proof. eexists;vm_compute;reflexivity. Qed.
End QJd.

Module QpA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Example ws_order_checks:Yave YGY=true /\YGY YMT=true /\
keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))YAa=true /\
keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))Yec=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YljY input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists ws bs,FLOOKUP(globals t)(strlit "u256_ws")=Some(ValWord ws) /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs.
Proof.
intros D start Site Run;set(root:=Yh guestFn_state_init)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct ws_order_checks as(Obs & Mk & Kf & _).
destruct(YgP _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u & last & Path & At & _ & Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YaxG start u YGY YMT M(Yad _ _ _ D)(YGk _ _ D)Obs Mk Visit)
as(ws & _ & Gu & (bs & H & Low & Hi)).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaB(Yk2(strlit "bs")80)YAa u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Wm:FLOOKUP(globals mid)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Gu]. }
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
pose proof(proj1(YP _ _ _ _ Alloc Mu))as Cm.
exists ws,bs;split;[|split;[|exact Low]].
- rewrite Gl,(Yao _ _ YaLV(YAa,mid)Cm Kf _ _ Init);exact Wm.
- rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YAa,mid)Cm initialized_block_key_frame _ _ Init);exact Bs.
Qed.
Theorem YfPS input ctxt s0 k st p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->reached Yec st p u ->
exists ws bs,FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs.
Proof.
intros D start Site To.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YljY input ctxt s0 k _ _ _ D E Run)as(ws & bs & Ws & Bs & Bound).
destruct ws_order_checks as(_ & _ & _ & Kt).
pose proof(proj1(path_mapped _ _ _ _ M Site))as Cs.
exists ws,bs;split;[|split;[|exact Bound]].
- rewrite(proj2(Yam _ _ YaLV _ _ _ _ Cs Kt To));exact Ws.
- rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)To));exact Bs.
Qed.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).


 
End QpA.

Module QsU.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.

Import QrR Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QaC.
Import Qaa QGc QAq QEG Qx7.
Import QFS QGd QGq.
Import QEL QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import Qab QbD QZ QcqG QcqH Qdq QnH QaP.
Import QIb Q9l Qg8 Qao.
Import QaU QHO Qch Qax QIa Qkp Qei Qfo.
Definition Yrb:=Yh guestFn_calculate_blob_gas_price.
Example blob_digit_checks pack:let mark:=YafI pack in
mark Yrb=false /\ excludes_site(YhI mark(fun _=>false))(fun _=>true)Yrb=true /\
excludes_site YbZm Yfg7 Yrb=true.
Proof. destruct pack;vm_compute;repeat split;reflexivity. Qed.
Theorem Yfvj {F}pack(start en s:state 64 F):
code start=Yi ->reached QG.entry_call start Yrb en ->reached Yrb en(Ybqu pack)s ->
exists p u args ls rt,reached QG.entry_call start p u /\reached Yrb en p u /\
(if pack then p=Yaxb false \/p=Yaxb true else p=YaXG) /\
YJ p(Y3b pack)args /\QJ.entry_call u(Y3b pack)args(Ybqu pack)ls rt /\
s=set_locals ls(dec_clock u).
Proof.
intros C Root R;destruct(digits_body_origin pack)as(Mark & _ & Decls & Parents & _);destruct(blob_digit_checks pack)as(Off & No & Safe);pose proof(YN _ _ C _ _ Root)as Ce.
destruct(Ygb(YafI pack)(fun _=>false)(fun f=>bool_decide(f=Y3b pack))Decls Parents _ en s _ Ce No Off R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
destruct validation_digit_sites as(Closed & _ & Packs & Wrappers).
pose proof(YaT _ _ Closed Yrb en p u Ce Safe At)as Good.
exists p,u,args,ls,rt;split;[exact Full|split;[exact At|split;[|auto]]].
destruct pack.
- assert(Mp:Ybqs p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with YbZm ?site=false=>change(negb(Ybqs site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(Yc9 Ybqs _ _ _ _ C Full Mp)as In;rewrite Packs in In;destruct In as[<-|[<-|[]]];auto.
- assert(Mp:YaXF p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with YbZm ?site=false=>change(negb(YaXF site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(Yc9 YaXF _ _ _ _ C Full Mp)as In;rewrite Wrappers in In;destruct In as[<-|[]];reflexivity.
Qed.
Definition YhKR {F}(s:state 64 F)(ws:word 64):=forall f(vs:list(panSem.v 64))pc ls sh,Ya3R f=true ->
lookup_code Yi f vs=Some(pc,(ls,sh)) ->forall u v rv,reached Yrb s pc u ->evaluate(pc,u)=(Some(panSem.Return rv),v) ->
forall a,w2n ws+640<=w2n a ->memory v a=memory u a.
Lemma YhKS {F}(start en:state 64 F)ws:
mapped start ->reached QG.entry_call start Yrb en ->FLOOKUP(globals en)Yg3=Some(ValWord ws) ->YhKR en ws.
Proof.
intros M Root Ws f vs pc ls sh Writer Lookup u v rv Reach Run a Above.
assert(Keep:forall p call,reached Yrb en p call ->FLOOKUP(globals call)Yg3=Some(ValWord ws)).
{ intros p call At;rewrite(proj2(Yam _ _ workspace_table_checked Yrb en p call(YN _ _(proj1 M)_ _ Root)eq_refl At));exact Ws. }
apply orb_true_iff in Writer as[W|W];apply bool_decide_spec in W;subst f.
- assert(Fn:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc;destruct(Yfvj true start en u(proj1 M)Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
assert(S:exists num,p=Yaxb num)by(destruct Sites as[->| ->];[exists false|exists true];reflexivity).
destruct S as[num ->];destruct Here as[_ <-];exact(Ygye num start call v ps rt ws a rv M Full E(Keep _ _ At)Above Run).
- assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(QAq.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc.
destruct(Yfvj false start en u(proj1 M)Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
subst p;destruct Here as[_ <-];exact(Ygyu start call v ps rt ws a rv M Full E(Keep _ _ At)Above Run).
Qed.

Import Qj6 QtS.
Example blob_fee_returns_checked:checked_frame_control YM1(fees_checked 9)Yrb=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbUI {F}(start en t:state 64 F)ws rv:
mapped start ->reached QG.entry_call start Yrb en ->
FLOOKUP(globals en)Yg3=Some(ValWord ws) ->
evaluate(Yrb,en)=(Some(panSem.Return rv),t) ->
forall a,w2n ws+640<=w2n a ->memory t a=memory en a.
Proof.
intros M At W Run a High;set(P:=fun u:state 64 F=>memory u a=memory en a).
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Writers:YwI Yrb en P Ya3R).
{ intros f vs pc ls sh H L u v val R E Prev.
change(memory v a=memory en a);exact(eq_trans(YhKS start en ws M At W f vs pc ls sh H L u v val R E a High)Prev). }
exact(YKw Yrb en P C YM1(fees_checked 9)
(YesV Yrb en P 9 C Writers) (Yaoq Yrb en P)
Yrb blob_fee_returns_checked en t _(reached_root _ _)Run Logic.I eq_refl).
Qed.
End QsU.

Module Quq.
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
Import QcM QsU.
End Quq.

Module QzU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5.
Local Opaque Yi guestAst evaluate.
 
Definition ixi(ie:ienv):renv:=map(fun p=>(fst p,snd(snd p)+1))ie.
Lemma okIx_ixi {F} ie(s:state 64 F):iok ie s ->okIx(ixi ie)s.
Proof.
intros O i b iv I L;unfold ixi in I;apply in_map_iff in I as([y[lo hi]] & Eq & I);cbn in Eq;injection Eq as <- <-.
destruct(O y lo hi I)as(w & Lw & B);rewrite L in Lw;injection Lw as ->;lia.
Qed.
Lemma okIx_app {F} a b(s:state 64 F):okIx a s ->okIx b s ->okIx(a++b)s.
Proof. intros A B i bd iv I L;apply in_app_or in I as[I|I];[exact(A i bd iv I L)|exact(B i bd iv I L)]. Qed.
Lemma Yr1 {F}(s:state 64 F):rok[]s.
Proof. intros x y wx wy[]. Qed.
Section ProvI.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
 
Variable ispec:funname->list(nat*(N*N)).
Definition Yco7(ie:ienv)(args:list(exp 64))(jb:nat*(N*N)):bool:=match nth_error args(fst jb)with
| Some e=>match aev ie[]e with Some(lo,hi)=>(fst(snd jb)<=?lo) && (hi<=?snd(snd jb)) |None=>false end |None=>false end.
Definition cokI(env ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:=callok isW wreq spec inS stat env(ixi ie++ix)f args &&
(isW f || forallb(Yco7 ie args)(ispec f)).
 
Definition dpat(e:exp 64):option(bool*varname*exp 64*word 64):=match e with
| Op asm.Add[Var Global g;Panop Mul[E;Const k]]=>Some(true,g,E,k)
| Op asm.Add[Var Local x;Panop Mul[E;Const k]]=>Some(false,x,E,k) |_=>None end.
Lemma YfRT e gl x E k:dpat e=Some(gl,x,E,k) ->e=Op asm.Add[Var(if gl then Global else Local)x;Panop Mul[E;Const k]].
Proof. unfold dpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <- <- <-;reflexivity. Qed.
Definition decI(y:varname)(e:exp 64)(env:renv)(ie:ienv):renv:=match dpat e with
| Some(gl,x,E,k)=>match(if gl then aget stat x else aget env x),aev ie[]E with
| Some r,Some(_,hi)=>if hi*w2n k<=?r then(y,r-hi*w2n k)::ck(neqv y)env else decenv stat y e env |_,_=>decenv stat y e env end
| None=>decenv stat y e env end.
Lemma Yi7C {F}(s:state 64 F)H b E k ie val lo hi r pb:H<dimword 64 ->iok ie s ->aev ie[]E=Some(lo,hi) ->hi*w2n k<=r ->
eval s b=Some(ValWord pb) ->w2n pb+r<=H ->eval s(Op asm.Add[b;Panop Mul[E;Const k]])=Some val ->
exists w,val=ValWord w /\w2n w+(r-hi*w2n k)<=H.
Proof.
intros Hd Ii Ae Le Eb Rb Ev.
destruct(YHu _ _ _ _ Ev)as(pa & mb & Ea & Mb & ->);rewrite Eb in Ea;injection Ea as <-.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Y7c ie[]s Ii(Yr1 s)E lo hi ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
exists(pb+xe*k)%w;split;[reflexivity|].
assert(Mk:w2n xe*w2n k<=hi*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YVo by exact Mk';lia);rewrite YVo by exact Mk';lia.
Qed.
Definition pokI(env ix:renv)(ie:ienv)(e:exp 64)(n:N):bool:=YNq stat env(ixi ie++ix)e n.
Fixpoint chkI(se:senv)(env ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkI se env ix ie a && chkI se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)(post[]a ie)b
| If g a b=>chkI se env ix(refT[]g ie)a && chkI se env ix(refF g ie)b
| While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with
| Some J=>chkI se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b |None=>false end
| Dec y sh e b=>chkI((y,sh)::se)(decI y e env ie)(ck(neqv y)ix)(iassign ie[]y e)b
| DecCall y sh f args b=>cokI env ix ie f args && chkI((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)(ikill y ie)b
| panLang.Call o f args=>cokI env ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkI(srem key se)(ck(neqv key)env)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>pokI env ix ie de(8*n) |None=>false end end
| StoreByte de _=>pokI env ix ie de 1
| _=>true end.
Lemma decI_ok {F} H env ie(s:state 64 F)y e0 val:H<dimword 64 ->okH H env s ->okG H stat s ->iok ie s ->eval s e0=Some val ->okH H(decI y e0 env ie)(set_var y val s).
Proof.
intros Hd O Og Ii Ev.
assert(Kp:okH H(ck(neqv y)env)(set_var y val s))by(apply(okH_keep H env _ s _ O);intros k K;apply YgK;exact(Yru y k K)).
pose proof(YdqL isW wreq spec inS stat H env s y e0 val Hd O Og Ev)as Df.
unfold decI;destruct(dpat e0)as[[[[gl x]E]k]|]eqn:Dp;[|exact Df].
pose proof(YfRT e0 gl x E k Dp)as Sh.
destruct(if gl then aget stat x else aget env x)as[r|]eqn:Ag;[|exact Df];destruct(aev ie[]E)as[[lo hi]|]eqn:Ae;[|exact Df].
destruct(hi*w2n k<=?r)eqn:Le;[|exact Df];apply N.leb_le in Le.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as ->.
rewrite Sh in Ev;destruct(YHu _ _ _ _ Ev)as(pa & mb & Ea & _ & _).
assert(Rb:w2n pa+r<=H).
{ destruct gl;cbn[eval]in Ea;[exact(Og _ _ _(YaFj _ _ _ Ag)Ea)|exact(O _ _ _(YaFj _ _ _ Ag)Ea)]. }
destruct(Yi7C s H _ E k ie(ValWord p0)lo hi r pa Hd Ii Ae Le Ea Rb Ev)as(w & Q & B);injection Q as ->;exact B.
Qed.
Section ActI.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma chkI_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkI se env ix ie p=true ->okH H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ix' ie',chkI se' env' ix' ie' q=true /\okH H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[chkI]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI x e0 env ie),(ck(neqv x)ix),(iassign ie[]x e0);split;[exact A|split;[|split;[|split]]].
+ exact(decI_ok H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply YgK;exact(Yru x k K).
+ exact(Yco8[]s x e0 val ie Ii(Yr1 s)H0).
+ exact(YDD se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[tauto|split;[|split;[|split]]].
+ apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(YakG[](p,s)ie None u eq_refl Ii(Yr1 s)H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(YEb(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yr1 s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+ exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(Ya5z g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkI];rewrite(YaV8 _ 7 J Cl),!YaM1;exact A|split;[|split;[|split]]];
[apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|refine(Ya5w _ _ u Cl(YakG[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yr1 _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(Y6G se s _ key So);intros x N;rewrite YgK by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(YDD se _ key sh val So' Hs)end. }
3:{ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(YaAA s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(Yauw s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-;lia.
Qed.
Theorem chkI_sound se env ix ie q(u:state 64 F):chkI se env ix ie b=true ->okH H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ix' ie',chkI se' env' ix' ie' q=true /\okH H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' & env' & ix' & ie' & A' & O' & Oi' & Ii' & S');exact(chkI_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActI.
Lemma storeI_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkI se env ix ie(panLang.Store de dv)=true ->Yi5 de=None ->
okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkI]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Yaik se s dv v n So V Vs);exact(Yaxy isW wreq spec inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D).
Qed.
Lemma byteI_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkI se env ix ie(StoreByte de dv)=true ->
okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros Hd A O Oi Ii Og D;cbn[chkI]in A;exact(Yaxy isW wreq spec inS stat H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D). Qed.
Lemma cokI_of se env ix ie q f args:chkI se env ix ie q=true ->YJ q f args ->cokI env ix ie f args=true.
Proof. intros A Here;destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[chkI]in A;apply andb_true_iff in A;tauto. Qed.
Definition ie0(f:funname):ienv:=map(fun jb=>(pname f(fst jb),snd jb))(ispec f).
Definition fcheckI(f:funname):bool:=match FLOOKUP Yi f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && forallb(fun jb=>Nat.ltb(fst jb)(length ps))(ispec f) &&
chkI ps(env0 spec f)[] (ie0 f)bd |None=>false end.
Lemma entry_okI {F} H(s:state 64 F)f args bd ls rt:H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->
fcheckI f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->
(forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
chkI(params f)(env0 spec f)[] (ie0 f)bd=true /\okH H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0 f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs & Av & L & _)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckI,ie0,env0,pname,params in *;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YaIC _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Yby3 ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YaxX _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(YNu _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YNu _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YaIC _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalI.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkI se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckI f=true.
Lemma Ybtf {G}(x:state 64 G):iok[]x.
Proof. intros y lo hi[]. Qed.
Theorem actI_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkI se env ix ie q=true /\okH H env u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chkI_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(Ybtf _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(YakS rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(YakS rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
pose proof(cokI_of se env ix ie p f args Ap Here)as Cok;unfold cokI in Cok;apply andb_true_iff in Cok as(Cok & Ci);rewrite Wf in Ci;cbn[orb]in Ci.
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold Yco7 in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(Y7c ie[]s Iip(Yr1 s)x l h v Ae Ev)as(w & -> & Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs & Av & _);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
destruct(Ye4D isW wreq spec inS stat H env _ f args s Hd Cok Wf Op Oix(HGall p s(Yjv isW rb start _ _ _ _ A)))as(Si & Bds).
pose proof(YN _ _ C _ _(Yjv isW rb start _ _ _ _ A))as Cs.
destruct(entry_okI H s f args bd ls rt Hd Cs En(Fall f Si)Bds Iarg)as(Ab & Ob & Sb & Ib).
refine(chkI_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yjv isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(Yjv isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem actI_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yi5 de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A K D V;destruct(actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(storeI_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem actI_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros A D;destruct(actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(byteI_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))D).
Qed.
Theorem actI_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YJ q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros A Here Wf;destruct(actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(Yd4V isW wreq spec inS stat H env _ f args s Hd(proj1(proj1(andb_true_iff _ _)(cokI_of se env ix ie q f args Ap Here)))Wf Op(okIx_app _ _ s(okIx_ixi ie s Iip)Oip)(HGall _ _(Yjv isW rb start _ _ _ _ A))).
Qed.


End GlobalI.
End ProvI.
End QzU.

Module QB1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU Qab QaC QDe QaY.
Local Opaque Yi guestAst evaluate.
 
Section ProvA.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Definition mpat(e:exp 64):option(word 64*exp 64):=match e with Panop Mul[Const k;a]=>Some(k,a) |_=>None end.
Lemma YjJZ e k a:mpat e=Some(k,a) ->e=Panop Mul[Const k;a].
Proof. unfold mpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <-;reflexivity. Qed.
Definition xval(ie:ienv)(e:exp 64):option N:=match aev ie[]e with
| Some(lo,hi)=>if(lo=?hi) &&(lo<?W64)then Some lo else None
| None=>match mpat e with Some(k,a)=>match aev ie[]a with Some(lo,hi)=>if(lo=?hi) &&(w2n k*lo<?W64)then Some(w2n k*lo)else None |None=>None end |None=>None end end.
Lemma Yd6A {F} ie(s:state 64 F)e c v:iok ie s ->xval ie e=Some c ->eval s e=Some v ->v=ValWord(n2w c).
Proof.
intros Ii X E;unfold xval in X;destruct(aev ie[]e)as[[lo hi]|]eqn:A.
- destruct((lo=?hi) &&(lo<?W64))eqn:B;[|discriminate X];injection X as <-.
apply andb_true_iff in B as(B1 & _);apply N.eqb_eq in B1;subst hi.
destruct(Y7c ie[]s Ii(Yr1 s)e lo lo v A E)as(x & -> & Bx);f_equal;rewrite <-(n2w_w2n x);f_equal;lia.
- destruct(mpat e)as[[k a]|]eqn:M;[|discriminate X];rewrite(YjJZ e k a M)in E.
destruct(aev ie[]a)as[[lo hi]|]eqn:Aa;[|discriminate X].
destruct((lo=?hi) &&(w2n k*lo<?W64))eqn:B;[|discriminate X];injection X as <-.
apply andb_true_iff in B as(B1 & B2);apply N.eqb_eq in B1;apply N.ltb_lt in B2;subst hi.
cbn[eval extra.OPT_MMAP]in E;destruct(eval s a)as[va|]eqn:Ea;[|discriminate E].
destruct(Y7c ie[]s Ii(Yr1 s)a lo lo va Aa Ea)as(x & -> & Bx);cbn in E;injection E as <-.
f_equal;apply w2n_11;rewrite YVo by(unfold W64 in B2;change(dimword 64)with 18446744073709551616;nia).
rewrite w2n_n2w,N.mod_small by(unfold W64 in B2;change(dimword 64)with 18446744073709551616;nia);nia.
Qed.
Definition opPair(e:exp 64):option(asm.binop*exp 64*exp 64):=match e with Op op[a;b]=>Some(op,a,b) |_=>None end.
Lemma opPair_sound e op a b:opPair e=Some(op,a,b) ->e=Op op[a;b].
Proof. unfold opPair;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <- <-;reflexivity. Qed.
Definition csub1(ie:ienv)(a:exp 64):exp 64:=match xval ie a with Some c=>Const(n2w c) |None=>a end.
Lemma YfLG {F} ie(s:state 64 F)a v:iok ie s ->eval s a=Some v ->eval s(csub1 ie a)=Some v.
Proof. intros Ii E;unfold csub1;destruct(xval ie a)as[c|]eqn:X;[rewrite(Yd6A ie s a c v Ii X E);reflexivity|exact E]. Qed.
 
Definition csub(ie:ienv)(e:exp 64):exp 64:=match xval ie e with Some c=>Const(n2w c)
|None=>match opPair e with Some(op,a,b)=>Op op[csub1 ie a;csub1 ie b] |None=>e end end.
Definition altok(env ix:renv)(ie:ienv)(args:list(exp 64))(al:list(nat*N)*list(nat*(N*N))):bool:=
forallb(fun jr=>match nth_error args(fst jr)with Some e=>YNq stat env(ixi ie++ix)(csub ie e)(snd jr) |None=>false end)(fst al) &&
forallb(Yco7 ie args)(snd al).
Definition cokA(env ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:=
if isW f then match wreq f(map(csub ie)args)with Some rs=>forallb(fun r=>YNq stat env(ixi ie++ix)(fst r)(snd r))rs |None=>false end
else inS f && existsb(altok env ix ie args)(alts f).
Definition aconst(ie:ienv)(a:exp 64):option(word 64):=match cval a with Some w=>Some w
|None=>match xval ie a with Some c=>Some(n2w c) |None=>None end end.
Lemma YbTl {F} ie(s:state 64 F)a w v:iok ie s ->aconst ie a=Some w ->eval s a=Some v ->v=ValWord w.
Proof.
intros Ii C E;unfold aconst in C;destruct(cval a)as[w0|]eqn:Cv.
- injection C as <-;rewrite(YaAA s a w0 Cv)in E;injection E as <-;reflexivity.
- destruct(xval ie a)as[c|]eqn:X;[|discriminate C];injection C as <-;exact(Yd6A ie s a c v Ii X E).
Qed.
Definition iassignA(ie:ienv)(y:varname)(e:exp 64):ienv:=match xval ie e with Some c=>iset ie y(c,c) |None=>iassign ie[]y e end.
Lemma iassignA_ok {F}(s:state 64 F)y e val ie:iok ie s ->eval s e=Some val ->iok(iassignA ie y e)(set_var y val s).
Proof.
intros Ii E;unfold iassignA;destruct(xval ie e)as[c|]eqn:X;[|exact(Yco8[]s y e val ie Ii(Yr1 s)E)].
rewrite(Yd6A ie s e c val Ii X E);apply(YaWm y(c,c)ie s(n2w c)Ii).
unfold xval in X;destruct(aev ie[]e)as[[lo hi]|];
[destruct((lo=?hi) &&(lo<?W64))eqn:B;[|discriminate X];injection X as <-;apply andb_true_iff in B as(_ & B);apply N.ltb_lt in B
|destruct(mpat e)as[[k a]|];[|discriminate X];destruct(aev ie[]a)as[[lo hi]|];[|discriminate X];
destruct((lo=?hi) &&(w2n k*lo<?W64))eqn:B;[|discriminate X];injection X as <-;apply andb_true_iff in B as(_ & B);apply N.ltb_lt in B];
cbn[fst snd];rewrite w2n_n2w,N.mod_small by(unfold W64 in B;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition cbdcA(y f:funname)(args:list(exp 64))(env:renv)(ie:ienv):renv:=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc")then match args with[a]=>match aconst ie a with Some w=>(y,w2n w)::e' |None=>e' end |_=>e' end else e'.
 
Definition gdec(ie:ienv)(g:exp 64):option bool:=match g with
| Cmp asm.Equal a b=>match aev ie[]a,aev ie[]b with
| Some(la,ha),Some(lb,hb)=>if(ha<?lb) ||(hb<?la)then Some false else if(la=?ha) &&(lb=?hb) &&(la=?lb)then Some true else None |_,_=>None end
| Cmp asm.NotEqual a b=>match aev ie[]a,aev ie[]b with
| Some(la,ha),Some(lb,hb)=>if(ha<?lb) ||(hb<?la)then Some true else if(la=?ha) &&(lb=?hb) &&(la=?lb)then Some false else None |_,_=>None end
| _=>None end.
Lemma Yam4 {F} ie g(s:state 64 F)w bv:gdec ie g=Some bv ->iok ie s ->eval s g=Some(ValWord w) ->if bv then w<>n2w 0 else w=n2w 0.
Proof.
intros D Ii E;destruct g as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm a b|sf e1 e2| | |];try discriminate D.
assert(Ev:exists wa wb,eval s a=Some(ValWord wa) /\eval s b=Some(ValWord wb) /\w=(if asm.word_cmp cm wa wb then n2w 1 else n2w 0)).
{ revert E;cbn[eval];destruct(eval s a)as[[[wa]| |]|];try discriminate;destruct(eval s b)as[[[wb]| |]|];try discriminate.
intro E;injection E as E;exists wa,wb;split;[reflexivity|split;[reflexivity|]];rewrite <-E;destruct(asm.word_cmp cm wa wb);reflexivity. }
destruct Ev as(wa & wb & Ea & Eb & ->).
destruct cm;try discriminate D;cbn[gdec]in D;
(destruct(aev ie[]a)as[[la ha]|]eqn:Aa;[|discriminate D]);(destruct(aev ie[]b)as[[lb hb]|]eqn:Ab;[|discriminate D]);
destruct(Y7c ie[]s Ii(Yr1 s)a la ha _ Aa Ea)as(xa & Qa & Ba);injection Qa as <-;
destruct(Y7c ie[]s Ii(Yr1 s)b lb hb _ Ab Eb)as(xb & Qb & Bb);injection Qb as <-;cbn[asm.word_cmp].
- destruct((ha<?lb) ||(hb<?la))eqn:Sep.
+ injection D as <-;apply orb_true_iff in Sep;assert(Ne:wa<>wb)by(intro Q;subst;destruct Sep as[S|S];apply N.ltb_lt in S;lia).
destruct(bool_decide(wa=wb))eqn:Bd;[apply bool_decide_spec in Bd;contradiction|reflexivity].
+ destruct((la=?ha) &&(lb=?hb) &&(la=?lb))eqn:Same;[|discriminate D];injection D as <-.
repeat rewrite andb_true_iff in Same;destruct Same as((S1 & S2) & S3);apply N.eqb_eq in S1,S2,S3.
assert(Q:wa=wb)by(apply w2n_11;lia);subst;rewrite bool_decide_eq_true_2 by reflexivity;discriminate.
- destruct((ha<?lb) ||(hb<?la))eqn:Sep.
+ injection D as <-;apply orb_true_iff in Sep;assert(Ne:wa<>wb)by(intro Q;subst;destruct Sep as[S|S];apply N.ltb_lt in S;lia).
destruct(bool_decide(wa=wb))eqn:Bd;[apply bool_decide_spec in Bd;contradiction|cbn;discriminate].
+ destruct((la=?ha) &&(lb=?hb) &&(la=?lb))eqn:Same;[|discriminate D];injection D as <-.
repeat rewrite andb_true_iff in Same;destruct Same as((S1 & S2) & S3);apply N.eqb_eq in S1,S2,S3.
assert(Q:wa=wb)by(apply w2n_11;lia);subst;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity.
Qed.
Fixpoint exits(ie:ienv)(p:prog 64):bool:=match p with
| panLang.Return _=>true
| panLang.Call None _ _=>true
| Seq a b=>exits ie a || exits(post[]a ie)b
| If g a b=>match gdec ie g with Some true=>exits(refT[]g ie)a |Some false=>exits(refF g ie)b
|None=>exits(refT[]g ie)a && exits(refF g ie)b end
| Dec y _ e b=>exits(iassign ie[]y e)b
| DecCall y _ _ _ b=>exits(ikill y ie)b
| _=>false end.
Lemma exits_sound {F} p:forall ie(s t:state 64 F),exits ie p=true ->iok ie s ->evaluate(p,s)<>(None,t).
Proof.
induction p as[|x sh e p IHp|vk x e|x pop es|ea eb|ea eb|ea eb|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f l|x sh f l p IHp|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
intros ie s0 t0 X Ii E;cbn[exits]in X;try discriminate X.
- destruct(YdH _ _ _ _ _ _ E)as(v & u & Ev & Eb & _).
exact(IHp _ _ _ X(Yco8[]s0 x e v ie Ii(Yr1 s0)Ev)Eb).
- destruct(Ya3 _ _ _ _ E)as(u & Ea & Eb);apply orb_true_iff in X as[X|X];[exact(IHp1 _ _ _ X Ii Ea)|].
exact(IHp2 _ _ _ X(YakG[](p1,s0)ie None u eq_refl Ii(Yr1 s0)Ea(or_introl eq_refl))Eb).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s0 e)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
assert(Xa:exits(refT[]e ie)p1=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exact X|exfalso;exact(Nz(Yam4 ie e s0 w false Gd Ii G))|apply andb_true_iff in X;tauto]. }
exact(IHp1 _ _ _ Xa(refT_ok[]e ie s0 w Ii(Yr1 s0)G Nz)E).
+ apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
assert(Xb:exits(refF e ie)p2=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exfalso;exact(Yam4 ie e s0 _ true Gd Ii G eq_refl)|exact X|apply andb_true_iff in X;tauto]. }
exact(IHp2 _ _ _ Xb(refF_ok e ie s0 Ii G)E).
- destruct o;[discriminate X|exact(YayW _ _ _ _ E)].
- destruct(Yec7 _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val & u & last & _ & Ev & _).
refine(IHp _ _ _ X _ Ev).
apply(Y1g x ie s0 _ Ii);intros k Nk;rewrite Ysw by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
- exact(YdtH(panLang.Return e)eq_refl s0 t0 E).
Qed.
Definition pokA(env ix:renv)(ie:ienv)(e:exp 64)(n:N):bool:=pokI stat env ix ie e n || iptr[]stat env ie e n.
Fixpoint chkA(se:senv)(env ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkA se env ix ie a &&(exits ie a || chkA se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)(post[]a ie)b)
| If g a b=>match gdec ie g with Some true=>chkA se env ix(refT[]g ie)a |Some false=>chkA se env ix(refF g ie)b
|None=>chkA se env ix(refT[]g ie)a && chkA se env ix(refF g ie)b end
| While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with
| Some J=>chkA se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b |None=>false end
| Dec y sh e b=>chkA((y,sh)::se)(decI stat y e env ie)(ck(neqv y)ix)(iassignA ie y e)b
| DecCall y sh f args b=>cokA env ix ie f args && chkA((y,sh)::se)(cbdcA y f args env ie)(ck(neqv y)ix)(ikill y ie)b
| panLang.Call o f args=>cokA env ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkA(srem key se)(ck(neqv key)env)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>pokA env ix ie de(8*n) |None=>false end end
| StoreByte de _=>pokA env ix ie de 1
| _=>true end.
Section ActA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma chkA_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkA se env ix ie p=true ->okH H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ix' ie',chkA se' env' ix' ie' q=true /\okH H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[chkA]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassignA ie x e0);split;[exact A|split;[|split;[|split]]].
+ exact(decI_ok isW wreq(fun _=>[])inS stat H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply YgK;exact(Yru x k K).
+ exact(iassignA_ok s x e0 val ie Ii H0).
+ exact(YDD se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exits_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(YakG[](p,s)ie None u eq_refl Ii(Yr1 s)H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(YEb(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(Yam4 ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,ix,(refT[]g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
exact(refT_ok[]g ie s w Ii(Yr1 s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(Yam4 ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,ix,(refF g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
subst w;exact(refF_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yr1 s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(Ya5z g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkA];rewrite(YaV8 _ 7 J Cl),!YaM1;exact A|split;[|split;[|split]]];
[apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|refine(Ya5w _ _ u Cl(YakG[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yr1 _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(Y6G se s _ key So);intros x N;rewrite YgK by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(YDD se _ key sh val So' Hs)end. }
3:{ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YbTl ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(Yauw s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-;lia.
Qed.
Theorem chkA_sound se env ix ie q(u:state 64 F):chkA se env ix ie b=true ->okH H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ix' ie',chkA se' env' ix' ie' q=true /\okH H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' & env' & ix' & ie' & A' & O' & Oi' & Ii' & S');exact(chkA_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActA.
Lemma storeA_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkA se env ix ie(panLang.Store de dv)=true ->Yi5 de=None ->
okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkA]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Yaik se s dv v n So V Vs);unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(Yaxy isW wreq(fun _=>[])inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YcpZ[]stat H env ie s de(8*n)dst Hd O Og Ii(Yr1 s)A D)].
Qed.
Lemma byteA_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkA se env ix ie(StoreByte de dv)=true ->
okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros Hd A O Oi Ii Og D;cbn[chkA]in A;unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(Yaxy isW wreq(fun _=>[])inS stat H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YcpZ[]stat H env ie s de 1 dst Hd O Og Ii(Yr1 s)A D)].
Qed.
Lemma cokA_of se env ix ie q f args:chkA se env ix ie q=true ->YJ q f args ->cokA env ix ie f args=true.
Proof. intros A Here;destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[chkA]in A;apply andb_true_iff in A;tauto. Qed.
Lemma YbFa {F} ie(s:state 64 F)e v:iok ie s ->eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros Ii E;unfold csub;destruct(xval ie e)as[c|]eqn:X;[rewrite(Yd6A ie s e c v Ii X E);reflexivity|].
destruct(opPair e)as[[[op a]b]|]eqn:Op;[|exact E];rewrite(opPair_sound e op a b Op)in E.
cbn[eval extra.OPT_MMAP]in E|-*;destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(eval s b)as[vb|]eqn:Eb;[|discriminate E].
rewrite(YfLG ie s a va Ii Ea),(YfLG ie s b vb Ii Eb);exact E.
Qed.
Lemma wcallA_site {F} H env ix ie f args(s:state 64 F):H<dimword 64 ->cokA env ix ie f args=true ->isW f=true ->okH H env s ->okIx ix s ->iok ie s ->okG H stat s ->
exists rs,wreq f(map(csub ie)args)=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd A Wf O Oi Ii Og;unfold cokA in A;rewrite Wf in A;destruct(wreq f(map(csub ie)args))as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A.
exact(Yaxy isW wreq(fun _=>[])inS stat H env _ s x n a Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og(A(x,n)I)E).
Qed.
Definition ie0A(al:list(nat*N)*list(nat*(N*N)))(f:funname):ienv:=map(fun jb=>(pname f(fst jb),snd jb))(snd al).
Definition fcheckA(f:funname):bool:=match FLOOKUP Yi f with
| Some(ps,(bd,_))=>forallb(fun al=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(fst al) && forallb(fun jb=>Nat.ltb(fst jb)(length ps))(snd al) &&
chkA ps(env0(fun _=>fst al)f)[] (ie0A al f)bd)(alts f) |None=>false end.
Lemma entry_okA {F} H(s:state 64 F)f args bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->
fcheckA f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
chkA(params f)(env0(fun _=>fst al)f)[] (ie0A al f)bd=true /\okH H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0A al f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C(vs & Av & L & _)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckA,ie0A,env0,pname,params in *;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
rewrite forallb_forall in Fc;specialize(Fc al Ial).
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YaIC _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Yby3 ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YaxX _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(YNu _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YNu _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YaIC _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalA.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkA se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckA f=true.
Theorem actA_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkA se env ix ie q=true /\okH H env u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chkA_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(Ybtf _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(YakS rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(YakS rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
pose proof(cokA_of se env ix ie p f args Ap Here)as Cok;unfold cokA in Cok;rewrite Wf in Cok.
apply andb_true_iff in Cok as(Si & Ex);apply existsb_exists in Ex as(al & Ial & Alok);unfold altok in Alok;apply andb_true_iff in Alok as(Rooms & Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
pose proof(HGall p s(Yjv isW rb start _ _ _ _ A))as Og.
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Yaxy isW wreq(fun _=>[])inS stat H env _ s _ r a Hd Op Oix Og P(YbFa ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold Yco7 in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(Y7c ie[]s Iip(Yr1 s)x l h v Ae Ev)as(w & -> & Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs & Av & _);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
pose proof(YN _ _ C _ _(Yjv isW rb start _ _ _ _ A))as Cs.
destruct(entry_okA H s f args bd ls rt al Ial Hd Cs En(Fall f Si)Bds Iarg)as(Ab & Ob & Sb & Ib).
refine(chkA_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yjv isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(Yjv isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem actA_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yi5 de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A K D V;destruct(actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(storeA_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem actA_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros A D;destruct(actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(byteA_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))D).
Qed.
 
Theorem actA_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YJ q f args ->isW f=true ->
exists ie rs,iok ie s /\wreq f(map(csub ie)args)=Some rs /\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H) /\
forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros A Here Wf;destruct(actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
destruct(wcallA_site H env ix ie f args s Hd(cokA_of se env ix ie q f args Ap Here)Wf Op Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A)))as(rs & Rq & Bd).
exists ie,rs;split;[exact Iip|split;[exact Rq|split;[exact Bd|]]].
intros e v E;exact(YbFa ie s e v Iip E).
Qed.


End GlobalA.
End ProvA.
End QB1.

Module QC1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU QB1 Qab QaC QDe QaY Qrr.
Local Opaque Yi guestAst evaluate.
 
Definition symE:=list(varname*(varname*(N*N))).


Definition ckS(pr:varname->bool)(sym:symE):symE:=filter(fun e=>pr(fst e) && pr(fst(snd e)))sym.






Definition avar(a:exp 64):option varname:=match a with Var Local z=>Some z |_=>None end.


Definition apat0(a:exp 64):option(varname*word 64*bool):=match a with
| Op asm.Add[Var Local z;Const c]=>Some(z,c,true) | Panop Mul[Var Local z;Const k]=>Some(z,k,false) |_=>None end.


 
Definition apat(ie:ienv)(a:exp 64):option(varname*(N*N)):=match avar a with Some z=>Some(z,(1,0))
|None=>match apat0 a with
| Some(z,c,b)=>match aev ie[] (Var Local z)with
| Some(_,hi)=>if b then(if hi+w2n c<?W64 then Some(z,(1,w2n c))else None)else(if hi*w2n c<?W64 then Some(z,(w2n c,0))else None)
| None=>None end
| None=>None end end.


Lemma Yko0 {F} eid e(s t:state 64 F):evaluate(Raise eid e,s)<>(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP(eshapes s)eid),(eval s e);try destruct(_ && _)%bool;discriminate. Qed.
Fixpoint exitsS(ie:ienv)(p:prog 64):bool:=match p with
| panLang.Return _|Raise _ _=>true
| panLang.Call None _ _=>true
| Seq a b=>exitsS ie a || exitsS(post[]a ie)b
| If g a b=>match gdec ie g with Some true=>exitsS(refT[]g ie)a |Some false=>exitsS(refF g ie)b
|None=>exitsS(refT[]g ie)a && exitsS(refF g ie)b end
| Dec y _ e b=>exitsS(iassign ie[]y e)b
| DecCall y _ _ _ b=>exitsS(ikill y ie)b
| _=>false end.
Lemma exitsS_sound {F} p:forall ie(s t:state 64 F),exitsS ie p=true ->iok ie s ->evaluate(p,s)<>(None,t).
Proof.
induction p as[|x sh e p IHp|vk x e|x pop es|ea eb|ea eb|ea eb|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f l|x sh f l p IHp|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
intros ie s0 t0 X Ii E;cbn[exitsS]in X;try discriminate X.
- destruct(YdH _ _ _ _ _ _ E)as(v & u & Ev & Eb & _).
exact(IHp _ _ _ X(Yco8[]s0 x e v ie Ii(Yr1 s0)Ev)Eb).
- destruct(Ya3 _ _ _ _ E)as(u & Ea & Eb);apply orb_true_iff in X as[X|X];[exact(IHp1 _ _ _ X Ii Ea)|].
exact(IHp2 _ _ _ X(YakG[](p1,s0)ie None u eq_refl Ii(Yr1 s0)Ea(or_introl eq_refl))Eb).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s0 e)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
assert(Xa:exitsS(refT[]e ie)p1=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exact X|exfalso;exact(Nz(Yam4 ie e s0 w false Gd Ii G))|apply andb_true_iff in X;tauto]. }
exact(IHp1 _ _ _ Xa(refT_ok[]e ie s0 w Ii(Yr1 s0)G Nz)E).
+ apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
assert(Xb:exitsS(refF e ie)p2=true).
{ destruct(gdec ie e)as[[|]|]eqn:Gd;[exfalso;exact(Yam4 ie e s0 _ true Gd Ii G eq_refl)|exact X|apply andb_true_iff in X;tauto]. }
exact(IHp2 _ _ _ Xb(refF_ok e ie s0 Ii G)E).
- destruct o;[discriminate X|exact(YayW _ _ _ _ E)].
- destruct(Yec7 _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val & u & last & _ & Ev & _).
refine(IHp _ _ _ X _ Ev).
apply(Y1g x ie s0 _ Ii);intros k Nk;rewrite Ysw by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
- exact(Yko0 eid e s0 t0 E).
- exact(YdtH(panLang.Return e)eq_refl s0 t0 E).
Qed.
 
Definition lpat(g:exp 64):option(word 64*varname):=match g with Cmp asm.Lower(Const c)(Var Local z)=>Some(c,z) |_=>None end.
Lemma YjAA g c z:lpat g=Some(c,z) ->g=Cmp asm.Lower(Const c)(Var Local z).
Proof. unfold lpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <-;reflexivity. Qed.
Definition refFS(g:exp 64)(ie:ienv):ienv:=match lpat g with
| Some(c,z)=>match iget ie z with Some(lz,hz)=>if lz<=?w2n c then iset ie z(lz,N.min hz(w2n c))else ie |None=>iset ie z(0,w2n c)end
| None=>refF g ie end.
Lemma refFS_ok {F} g ie(s:state 64 F):iok ie s ->eval s g=Some(ValWord(n2w 0)) ->iok(refFS g ie)s.
Proof.
intros O G;unfold refFS;destruct(lpat g)as[[c z]|]eqn:Lp;[|exact(refF_ok g ie s O G)].
pose proof(YjAA g c z Lp)as ->.
assert(Wz:exists wz,FLOOKUP(locals s)z=Some(ValWord wz) /\w2n wz<=w2n c).
{ cbn[eval]in G;destruct(FLOOKUP(locals s)z)as[[[wz]| |]|]eqn:Lz;cbn in G;try discriminate G.
exists wz;split;[reflexivity|].
lazymatch type of G with context[if ?b then _ else _]=>destruct b eqn:Wc end.
- exfalso;injection G as G;vm_compute in G;discriminate G.
- apply N.nlt_ge;intro Q;pose proof(proj2(WORD_LO c wz)Q)as T;
lazymatch type of Wc with ?b=false=>assert(T':b=true)by exact T end;congruence. }
destruct Wz as(wz & Lz & Nl).
destruct(iget ie z)as[[lz hz]|]eqn:Gz.
2:{ intros y lo hi[Eq|I];[injection Eq as <- <- <-;exists wz;split;[exact Lz|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O y lo hi I). }
destruct(lz<=?w2n c)eqn:Le;[|exact O];apply N.leb_le in Le.
destruct(O z lz hz(YbfX _ _ _ Gz))as(wz' & Lz' & Bz);rewrite Lz in Lz';injection Lz' as <-.
intros y lo hi[Eq|I];[injection Eq as <- <- <-;exists wz;split;[exact Lz|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O y lo hi I).
Qed.
 
Definition postS(ie:ienv)(p:prog 64):ienv:=match p with
| If g a b=>if exitsS(refT[]g ie)a then post[]b(refFS g ie)else post[]p ie
| _=>post[]p ie end.
Lemma postS_sound {F} ie p(s t:state 64 F):iok ie s ->evaluate(p,s)=(None,t) ->iok(postS ie p)t.
Proof.
intros Ii E;assert(Df:iok(post[]p ie)t)by exact(YakG[](p,s)ie None t(proj2(forallb_forall _ _)(fun x(H:In x[])=>match H with end))Ii(Yr1 s)E(or_introl eq_refl)).
destruct p;try exact Df;cbn[postS].
destruct(exitsS(refT[]e ie)p1)eqn:X;[|exact Df].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok[]e ie s w Ii(Yr1 s)G Nz)E).
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
exact(YakG[](p2,s)(refFS e ie)None t eq_refl(refFS_ok e ie s Ii G)(Yr1 s)E(or_introl eq_refl)).
Qed.
Section ProvS.
Variable isW:funname->bool.
Variable wreqS:funname->list(exp 64)->option(list(exp 64*exp 64)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
 
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Definition symok(sym:symE)(d sz:exp 64):bool:=match avar d with
| Some x=>match avar sz with
| Some z=>existsb(fun e=>bool_decide(fst e=x) && bool_decide(fst(snd e)=z) &&(1<=?fst(snd(snd e))))sym
| None=>match apat0 sz with Some(z,k,false)=>existsb(fun e=>bool_decide(fst e=x) && bool_decide(fst(snd e)=z) &&(w2n k<=?fst(snd(snd e))))sym |_=>false end end
| None=>false end.
Definition reqok(env:renv)(sym:symE)(ix:renv)(ie:ienv)(r:exp 64*exp 64):bool:=match xval ie(snd r)with
| Some c=>YNq stat env(ixi ie++ix)(csub ie(fst r))c
| None=>symok sym(fst r)(snd r) ||match aev ie[] (snd r)with Some(_,hi)=>YNq stat env(ixi ie++ix)(csub ie(fst r))hi |None=>false end end.
Definition cokS(env:renv)(sym:symE)(ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:=
if isW f then match wreqS f args with Some rs=>forallb(reqok env sym ix ie)rs |None=>false end
else inS f && existsb(altok stat env ix ie args)(alts f).
Definition cbdcS(y f:funname)(args:list(exp 64))(sym:symE)(ie:ienv):symE:=
let s':=ckS(neqv y)sym in if bool_decide(f=strlit "alloc")then match args with
| [a]=>match apat ie a with Some(z,kc)=>if bool_decide(z=y)then s' else(y,(z,kc))::s' |None=>s' end |_=>s' end else s'.
Fixpoint chkS(se:senv)(env:renv)(sym:symE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkS se env sym ix ie a &&(exitsS ie a ||
chkS se(ck(fun k=>keeps_local k a)env)(ckS(fun k=>keeps_local k a)sym)(ck(fun k=>keeps_local k a)ix)(postS ie a)b)
| If g a b=>match gdec ie g with Some true=>chkS se env sym ix(refT[]g ie)a |Some false=>chkS se env sym ix(refFS g ie)b
|None=>chkS se env sym ix(refT[]g ie)a && chkS se env sym ix(refFS g ie)b end
| While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with
| Some J=>chkS se(ck(fun k=>keeps_local k b)env)(ckS(fun k=>keeps_local k b)sym)(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b |None=>false end
| Dec y sh e b=>chkS((y,sh)::se)(decI stat y e env ie)(ckS(neqv y)sym)(ck(neqv y)ix)(iassignA ie y e)b
| DecCall y sh f args b=>cokS env sym ix ie f args && chkS((y,sh)::se)(cbdcA y f args env ie)(cbdcS y f args sym ie)(ck(neqv y)ix)
(match rets f args ie with Some bd=>iset ie y bd |None=>ikill y ie end)b
| panLang.Call o f args=>cokS env sym ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkS(srem key se)(ck(neqv key)env)(ckS(neqv key)sym)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>pokA stat env ix ie de(8*n) |None=>false end end
| StoreByte de _=>pokA stat env ix ie de 1
| _=>true end.
End ProvS.


Section ProvS2.
Variable isW:funname->bool.
Variable wreqS:funname->list(exp 64)->option(list(exp 64*exp 64)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
 
Variable rets:funname->list(exp 64)->ienv->option(N*N).




Section ActS.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.




End ActS.




Definition fcheckS(f:funname):bool:=match FLOOKUP Yi f with
| Some(ps,(bd,_))=>forallb(fun al=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(fst al) && forallb(fun jb=>Nat.ltb(fst jb)(length ps))(snd al) &&
chkS isW wreqS alts inS stat rets ps(env0(fun _=>fst al)f)[] [] (ie0A al f)bd)(alts f) |None=>false end.


End ProvS2.
Section GlobalS.
Variable isW:funname->bool.
Variable wreqS:funname->list(exp 64)->option(list(exp 64*exp 64)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
 
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkS isW wreqS alts inS stat rets se0 en0[] [] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckS isW wreqS alts inS stat rets f=true.
Hypothesis HRall:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.






 




End GlobalS.
End QC1.

Module LinDom.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5.
Import ZArith.
Local Opaque Yi guestAst evaluate.
 
Definition lin:=(Z*list(varname*Z))%type.
Fixpoint lterm {F}(s:state 64 F)(ts:list(varname*Z)):option Z:=match ts with[]=>Some 0%Z
|(x,a)::r=>match FLOOKUP(locals s)x,lterm s r with Some(Val(Word w)),Some t=>Some(a*Z.of_N(w2n w)+t)%Z |_,_=>None end end.
Definition leval {F}(s:state 64 F)(L:lin):option Z:=option_map(Z.add(fst L))(lterm s(snd L)).
Fixpoint lins(x:varname)(a:Z)(ts:list(varname*Z)):list(varname*Z):=match ts with[]=>[(x,a)]
|(y,b)::r=>if bool_decide(y=x)then(y,(a+b)%Z)::r else(y,b)::lins x a r end.
Fixpoint lnormt(ts:list(varname*Z)):list(varname*Z):=match ts with[]=>[] |(x,a)::r=>lins x a(lnormt r)end.
Lemma YjAM {F}(s:state 64 F)x a ts:lterm s(lins x a ts)=lterm s((x,a)::ts).
Proof.
induction ts as[|[y b]r IH];cbn[lins lterm];[reflexivity|].
destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst y;cbn[lterm].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try reflexivity;destruct(lterm s r);[f_equal;lia|reflexivity].
- cbn[lterm];rewrite IH;cbn[lterm].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|],(FLOOKUP(locals s)y)as[[[w']| |]|];try reflexivity;
destruct(lterm s r);try reflexivity;f_equal;lia.
Qed.
Lemma YgmB {F}(s:state 64 F)ts:lterm s(lnormt ts)=lterm s ts.
Proof.
induction ts as[|[x a]r IH];[reflexivity|];cbn[lnormt];rewrite YjAM;cbn[lterm];rewrite IH;reflexivity.
Qed.




Definition ladd(L1 L2:lin):lin:=((fst L1+fst L2)%Z,snd L1++snd L2).
Definition lscale(k:Z)(L:lin):lin:=((k*fst L)%Z,map(fun p=>(fst p,(k*snd p)%Z))(snd L)).
Definition lsub(L1 L2:lin):lin:=ladd L1(lscale(-1)L2).
Definition lconst(c:Z):lin:=(c,[]).
Lemma YjAK {F}(s:state 64 F)t1 t2 v1 v2:lterm s t1=Some v1 ->lterm s t2=Some v2 ->lterm s(t1++t2)=Some(v1+v2)%Z.
Proof.
revert v1;induction t1 as[|[x a]r IH];intros v1 E1 E2;cbn[lterm app]in *;[injection E1 as <-;rewrite E2;f_equal;lia|].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try discriminate E1;destruct(lterm s r)as[t|]eqn:R;[|discriminate E1].
injection E1 as <-;rewrite(IH t eq_refl E2);f_equal;lia.
Qed.
Lemma YjAO {F}(s:state 64 F)k t v:lterm s t=Some v ->lterm s(map(fun p=>(fst p,(k*snd p)%Z))t)=Some(k*v)%Z.
Proof.
revert v;induction t as[|[x a]r IH];intros v E;cbn[lterm map fst snd]in *;[injection E as <-;f_equal;lia|].
destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try discriminate E;destruct(lterm s r)as[tr|]eqn:R;[|discriminate E].
injection E as <-;rewrite(IH tr eq_refl);f_equal;lia.
Qed.
Lemma Yaj3 {F}(s:state 64 F)L1 L2 v1 v2:leval s L1=Some v1 ->leval s L2=Some v2 ->leval s(ladd L1 L2)=Some(v1+v2)%Z.
Proof.
unfold leval,ladd;cbn[fst snd];destruct(lterm s(snd L1))as[t1|]eqn:T1;[|discriminate];destruct(lterm s(snd L2))as[t2|]eqn:T2;[|discriminate].
cbn;intros E1 E2;injection E1 as <-;injection E2 as <-;rewrite(YjAK s _ _ t1 t2 T1 T2);cbn;f_equal;lia.
Qed.
Lemma Yadp {F}(s:state 64 F)k L v:leval s L=Some v ->leval s(lscale k L)=Some(k*v)%Z.
Proof.
unfold leval,lscale;cbn[fst snd];destruct(lterm s(snd L))as[t|]eqn:T;[|discriminate].
cbn;intro E;injection E as <-;rewrite(YjAO s k _ t T);cbn;f_equal;lia.
Qed.
Lemma YV8 {F}(s:state 64 F)L1 L2 v1 v2:leval s L1=Some v1 ->leval s L2=Some v2 ->leval s(lsub L1 L2)=Some(v1-v2)%Z.
Proof. intros E1 E2;unfold lsub;rewrite(Yaj3 s _ _ v1(-1*v2)E1(Yadp s(-1)L2 v2 E2));f_equal;lia. Qed.
 
Fixpoint tmax(ie:ienv)(ts:list(varname*Z)):option Z:=match ts with[]=>Some 0%Z
|(x,a)::r=>match iget ie x,tmax ie r with Some(lo,hi),Some m=>Some((if(0<=?a)%Z then a*Z.of_N hi else a*Z.of_N lo)+m)%Z |_,_=>None end end.
Fixpoint tmin(ie:ienv)(ts:list(varname*Z)):option Z:=match ts with[]=>Some 0%Z
|(x,a)::r=>match iget ie x,tmin ie r with Some(lo,hi),Some m=>Some((if(0<=?a)%Z then a*Z.of_N lo else a*Z.of_N hi)+m)%Z |_,_=>None end end.
Definition lmax(ie:ienv)(L:lin):option Z:=option_map(Z.add(fst L))(tmax ie(lnormt(snd L))).
Definition lmin(ie:ienv)(L:lin):option Z:=option_map(Z.add(fst L))(tmin ie(lnormt(snd L))).
Lemma Yhhl {F} ie(s:state 64 F)ts mx mn:iok ie s ->tmax ie ts=Some mx ->tmin ie ts=Some mn ->exists v,lterm s ts=Some v /\(mn<=v<=mx)%Z.
Proof.
intro O;revert mx mn;induction ts as[|[x a]r IH];intros mx mn X N;cbn[tmax tmin lterm]in *.
- injection X as <-;injection N as <-;exists 0%Z;split;[reflexivity|lia].
- destruct(iget ie x)as[[lo hi]|]eqn:G;[|discriminate X].
destruct(tmax ie r)as[mr|];[|discriminate X];destruct(tmin ie r)as[nr|];[|discriminate N].
injection X as <-;injection N as <-.
destruct(IH mr nr eq_refl eq_refl)as(v & Ev & Bv).
destruct(O x lo hi(YbfX _ _ _ G))as(w & Lw & Bw);rewrite Lw,Ev.
exists(a*Z.of_N(w2n w)+v)%Z;split;[reflexivity|].
destruct(Z.leb_spec 0 a);nia.
Qed.
Lemma YlyY ie ts m:tmax ie ts=Some m ->exists n,tmin ie ts=Some n.
Proof.
revert m;induction ts as[|[x a]r IH];intros m X;cbn[tmax tmin]in *;[eauto|].
destruct(iget ie x)as[[lo hi]|];[|discriminate X];destruct(tmax ie r)as[mr|]eqn:R;[|discriminate X].
destruct(IH mr eq_refl)as(n & ->);eauto.
Qed.
Lemma YlyZ ie ts m:tmin ie ts=Some m ->exists n,tmax ie ts=Some n.
Proof.
revert m;induction ts as[|[x a]r IH];intros m X;cbn[tmax tmin]in *;[eauto|].
destruct(iget ie x)as[[lo hi]|];[|discriminate X];destruct(tmin ie r)as[mr|]eqn:R;[|discriminate X].
destruct(IH mr eq_refl)as(n & ->);eauto.
Qed.
Lemma YdEu {F} ie(s:state 64 F)L m:iok ie s ->lmax ie L=Some m ->exists v,leval s L=Some v /\(v<=m)%Z.
Proof.
intros O X;unfold lmax in X;destruct(tmax ie(lnormt(snd L)))as[t|]eqn:T;[|discriminate X];injection X as <-.
destruct(YlyY _ _ _ T)as(n & N);destruct(Yhhl ie s _ t n O T N)as(v & Ev & Bv).
rewrite YgmB in Ev;exists(fst L+v)%Z;split;[unfold leval;rewrite Ev;reflexivity|lia].
Qed.
Lemma YjvH {F} ie(s:state 64 F)L m:iok ie s ->lmin ie L=Some m ->exists v,leval s L=Some v /\(m<=v)%Z.
Proof.
intros O X;unfold lmin in X;destruct(tmin ie(lnormt(snd L)))as[t|]eqn:T;[|discriminate X];injection X as <-.
destruct(YlyZ _ _ _ T)as(n & N);destruct(Yhhl ie s _ n t O N T)as(v & Ev & Bv).
rewrite YgmB in Ev;exists(fst L+v)%Z;split;[unfold leval;rewrite Ev;reflexivity|lia].
Qed.
 
Definition YYB {F}(rels:list lin)(s:state 64 F):=forall R,In R rels ->exists v,leval s R=Some v /\(v<=0)%Z.


Definition leq0(ie:ienv)(L:lin):bool:=match lmax ie L with Some m=>(m<=?0)%Z |None=>false end.
End LinDom.

Module LinRel.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU QB1 QC1 LinDom QgM QCY QdP.
Local Opaque Yi guestAst evaluate.
 
Definition mults2:list Z:=[1;2;4;8;16]%Z.
Definition ent(ie:ienv)(rels:list lin)(L:lin):bool:=
leq0 ie L || existsb(fun R=>existsb(fun t=>leq0 ie(lsub L(lscale t R)))mults2)rels ||
existsb(fun R1=>existsb(fun R2=>existsb(fun t1=>existsb(fun t2=>leq0 ie(lsub(lsub L(lscale t1 R1))(lscale t2 R2)))mults2)mults2)rels)rels.
Lemma YeE4 {F} ie(s:state 64 F)L v:iok ie s ->leq0 ie L=true ->leval s L=Some v ->(v<=0)%Z.
Proof.
intros O E Ev;unfold leq0 in E;destruct(lmax ie L)as[m|]eqn:M;[|discriminate E];apply Z.leb_le in E.
destruct(YdEu ie s L m O M)as(v' & Ev' & B);rewrite Ev in Ev';injection Ev' as <-;lia.
Qed.
Lemma YeKz t:In t mults2 ->(0<=t)%Z.
Proof. unfold mults2;cbn;intuition lia. Qed.
Lemma YaAX {F} ie rels(s:state 64 F)L v:iok ie s ->YYB rels s ->ent ie rels L=true ->leval s L=Some v ->(v<=0)%Z.
Proof.
intros O R E Ev;unfold ent in E;apply orb_true_iff in E as[E|E];[apply orb_true_iff in E as[E|E]|].
- exact(YeE4 ie s L v O E Ev).
- apply existsb_exists in E as(Rr & Ir & E);apply existsb_exists in E as(t & It & E);pose proof(YeKz t It).
destruct(R Rr Ir)as(vr & Er & Br).
pose proof(YeE4 ie s _ _ O E(YV8 s L _ v(t*vr)Ev(Yadp s t Rr vr Er)));nia.
- apply existsb_exists in E as(R1 & I1 & E);apply existsb_exists in E as(R2 & I2 & E).
apply existsb_exists in E as(t1 & It1 & E);apply existsb_exists in E as(t2 & It2 & E).
pose proof(YeKz t1 It1);pose proof(YeKz t2 It2).
destruct(R R1 I1)as(v1 & E1 & B1);destruct(R R2 I2)as(v2 & E2 & B2).
pose proof(YeE4 ie s _ _ O E(YV8 s _ _ _(t2*v2)(YV8 s L _ v(t1*v1)Ev(Yadp s t1 R1 v1 E1))(Yadp s t2 R2 v2 E2)));nia.
Qed.
Lemma Y75 {F}(s:state 64 F)c:leval s(lconst c)=Some c.
Proof. unfold leval,lconst;cbn;f_equal;lia. Qed.
Definition lx(x:varname):lin:=(0%Z,[(x,1%Z)]).
Lemma Yagn {F}(s:state 64 F)x w:FLOOKUP(locals s)x=Some(ValWord w) ->leval s(lx x)=Some(Z.of_N(w2n w)).
Proof. intro L;unfold leval,lx;cbn[snd fst lterm];rewrite L;cbn[option_map ValWord];f_equal;ring. Qed.
Definition WM:Z:=18446744073709551615%Z.


Definition lbok {F}(s:state 64 F)(p:lin*lin)(w:word 64):=exists a b,leval s(fst p)=Some a /\leval s(snd p)=Some b /\(a<=Z.of_N(w2n w)<=b)%Z.
Definition afb(ie:ienv)(e:exp 64):option(lin*lin):=match aev ie[]e with Some(lo,hi)=>Some(lconst(Z.of_N lo),lconst(Z.of_N hi)) |None=>None end.
Lemma Yab6 {F} ie(s:state 64 F)e p v:iok ie s ->afb ie e=Some p ->eval s e=Some v ->exists w,v=ValWord w /\lbok s p w.
Proof.
intros O A E;unfold afb in A;destruct(aev ie[]e)as[[lo hi]|]eqn:Ae;[|discriminate A];injection A as <-.
destruct(Y7c ie[]s O(Yr1 s)e lo hi v Ae E)as(w & -> & B);exists w;split;[reflexivity|].
exists(Z.of_N lo),(Z.of_N hi);cbn[fst snd];rewrite !Y75;split;[reflexivity|split;[reflexivity|lia]].
Qed.
Section LB.
Variable ie:ienv.
Variable R:list lin.
Definition laddc(ra rb:option(lin*lin))(e:exp 64):option(lin*lin):=match ra,rb with
| Some(la,ha),Some(lb0,hb)=>if ent ie R(ladd(ladd ha hb)(lconst(-WM)))then Some(ladd la lb0,ladd ha hb)else afb ie e |_,_=>afb ie e end.
Definition lsubc(ra rb:option(lin*lin))(e:exp 64):option(lin*lin):=match ra,rb with
| Some(la,ha),Some(lb0,hb)=>if ent ie R(lsub hb la)then Some(lsub la hb,lsub ha lb0)else afb ie e |_,_=>afb ie e end.
Definition lmulc(k:word 64)(ra:option(lin*lin))(e:exp 64):option(lin*lin):=match ra with
| Some(la,ha)=>if ent ie R(ladd(lscale(Z.of_N(w2n k))ha)(lconst(-WM)))then Some(lscale(Z.of_N(w2n k))la,lscale(Z.of_N(w2n k))ha)else afb ie e |None=>afb ie e end.
 
Definition lmulsh(k c:word 64)(ra:option(lin*lin))(e:exp 64):option(lin*lin):=match ra with
| Some(_,ha)=>let q:=Z.of_N(w2n k/2^w2n c)in
if(w2n c<?64) &&(w2n k mod 2^w2n c=?0) && ent ie R(ladd(lscale q ha)(lconst(-WM)))then Some(lconst 0,lscale q ha)else afb ie e
|None=>afb ie e end.
Definition lshc(c:word 64)(ra:option(lin*lin))(e:exp 64):option(lin*lin):=match ra with
| Some(_,ha)=>if w2n c<?64 then Some(lconst 0,ha)else afb ie e |None=>afb ie e end.
Fixpoint lb(e:exp 64):option(lin*lin):=match e with
| Const c=>Some(lconst(Z.of_N(w2n c)),lconst(Z.of_N(w2n c)))
| Var Local x=>match iget ie x with Some _=>Some(lx x,lx x) |None=>None end
| Op asm.Add[a;b]=>laddc(lb a)(lb b)e
| Op asm.Sub[a;b]=>lsubc(lb a)(lb b)e
| Panop Mul[a;Const k]=>match a with panLang.Shift ast.Lsr a0(Const c)=>lmulsh k c(lb a0)e |_=>lmulc k(lb a)e end
| Panop Mul[Const k;b]=>lmulc k(lb b)e
| panLang.Shift ast.Lsr a(Const c)=>lshc c(lb a)e
| _=>afb ie e end.
Lemma YdFv {F}(s:state 64 F)a c v:w2n c<64 ->eval s(panLang.Shift ast.Lsr a(Const c))=Some v ->
exists wa,eval s a=Some(ValWord wa) /\v=ValWord(word_lsr wa(w2n c)).
Proof.
intro Lc;cbn[eval];destruct(eval s a)as[[[wa]| |]|];try discriminate;intro E;exists wa;split;[reflexivity|].
unfold wordLang.word_sh in E;cbn in E;rewrite(proj2(N.leb_gt 64(w2n c))Lc),andb_false_r in E;cbn in E;injection E as <-;reflexivity.
Qed.
Lemma YdHe {F}(s:state 64 F)a k v:eval s(Panop Mul[a;Const k])=Some v ->exists wa,eval s a=Some(ValWord wa) /\v=ValWord(wa*k)%w.
Proof. intro E;destruct(mul_inputs s a k v E)as(wa & Ea & ->);exists wa;split;[exact Ea|reflexivity]. Qed.
Lemma YjKG {F}(s:state 64 F)k b v:eval s(Panop Mul[Const k;b])=Some v ->exists wa,eval s b=Some(ValWord wa) /\v=ValWord(wa*k)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s b)as[[[wb]| |]|];try discriminate;intros[= <-];exists wb;split;[reflexivity|].
f_equal;apply WORD_MULT_COMM.
Qed.
Section LBS.
Context {F:Type}(s:state 64 F).
Hypothesis Ii:iok ie s.
Hypothesis Rk:YYB R s.
Definition lbres(a:exp 64)(r:option(lin*lin)):=forall p v,r=Some p ->eval s a=Some v ->exists w,v=ValWord w /\lbok s p w.
Lemma YjnS a b ra rb:lbres a ra ->lbres b rb ->lbres(Op asm.Add[a;b])(laddc ra rb(Op asm.Add[a;b])).
Proof.
intros Ha Hb p v A E;unfold laddc in A.
destruct ra as[[la ha]|];[|exact(Yab6 ie s _ p v Ii A E)];destruct rb as[[lb0 hb]|];[|exact(Yab6 ie s _ p v Ii A E)].
destruct(ent ie R _)eqn:En;[|exact(Yab6 ie s _ p v Ii A E)];injection A as <-.
destruct(YHu s a b v E)as(wa & wb & Ea & Eb & ->).
destruct(Ha _ _ eq_refl Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
destruct(Hb _ _ eq_refl Eb)as(xb & Qb & b1 & b2 & Lb & Ub & Bb);injection Qb as <-;cbn[fst snd]in Lb,Ub.
pose proof(YaAX ie R s _ _ Ii Rk En(Yaj3 s _ _ _ _(Yaj3 s _ _ _ _ Ua Ub)(Y75 s(-WM))))as W.
exists(wa+wb)%w;split;[reflexivity|];unfold lbok.
rewrite wadd by(unfold WM in W;change(dimword 64)with 18446744073709551616;lia).
exists(a1+b1)%Z,(a2+b2)%Z;cbn[fst snd];split;[exact(Yaj3 s _ _ _ _ La Lb)|split;[exact(Yaj3 s _ _ _ _ Ua Ub)|lia]].
Qed.
Lemma YjAI a b ra rb:lbres a ra ->lbres b rb ->lbres(Op asm.Sub[a;b])(lsubc ra rb(Op asm.Sub[a;b])).
Proof.
intros Ha Hb p v A E;unfold lsubc in A.
destruct ra as[[la ha]|];[|exact(Yab6 ie s _ p v Ii A E)];destruct rb as[[lb0 hb]|];[|exact(Yab6 ie s _ p v Ii A E)].
destruct(ent ie R _)eqn:En;[|exact(Yab6 ie s _ p v Ii A E)];injection A as <-.
destruct(Ycca s a b v E)as(wa & wb & Ea & Eb & ->).
destruct(Ha _ _ eq_refl Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
destruct(Hb _ _ eq_refl Eb)as(xb & Qb & b1 & b2 & Lb & Ub & Bb);injection Qb as <-;cbn[fst snd]in Lb,Ub.
pose proof(YaAX ie R s _ _ Ii Rk En(YV8 s _ _ _ _ Ub La))as W.
assert(Le:w2n wb<=w2n wa)by lia.
exists(wa-wb)%w;split;[reflexivity|];unfold lbok.
rewrite word_sub_w2n by(apply WORD_LS;exact Le).
exists(a1-b2)%Z,(a2-b1)%Z;cbn[fst snd];split;[exact(YV8 s _ _ _ _ La Ub)|split;[exact(YV8 s _ _ _ _ Ua Lb)|lia]].
Qed.
Lemma YdEv a k e ra:lbres a ra ->(forall v,eval s e=Some v ->exists wa,eval s a=Some(ValWord wa) /\v=ValWord(wa*k)%w) ->lbres e(lmulc k ra e).
Proof.
intros Ha Ev p v A E;unfold lmulc in A.
destruct ra as[[la ha]|];[|exact(Yab6 ie s _ p v Ii A E)].
destruct(ent ie R _)eqn:En;[|exact(Yab6 ie s _ p v Ii A E)];injection A as <-.
destruct(Ev v E)as(wa & Ea & ->).
destruct(Ha _ _ eq_refl Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
pose proof(YaAX ie R s _ _ Ii Rk En(Yaj3 s _ _ _ _(Yadp s _ _ _ Ua)(Y75 s(-WM))))as W.
exists(wa*k)%w;split;[reflexivity|];unfold lbok.
rewrite YVo by(unfold WM in W;change(dimword 64)with 18446744073709551616;nia).
exists(Z.of_N(w2n k)*a1)%Z,(Z.of_N(w2n k)*a2)%Z;cbn[fst snd];split;[exact(Yadp s _ _ _ La)|split;[exact(Yadp s _ _ _ Ua)|nia]].
Qed.
Lemma YjvI a0 k c ra:lbres a0 ra ->lbres(Panop Mul[panLang.Shift ast.Lsr a0(Const c);Const k])(lmulsh k c ra(Panop Mul[panLang.Shift ast.Lsr a0(Const c);Const k])).
Proof.
intros Ha p v A E;unfold lmulsh in A.
destruct ra as[[la ha]|];[|exact(Yab6 ie s _ p v Ii A E)].
destruct((w2n c<?64) &&(w2n k mod 2^w2n c=?0) && ent ie R _)eqn:Cnd;[|exact(Yab6 ie s _ p v Ii A E)];injection A as <-.
repeat rewrite andb_true_iff in Cnd;destruct Cnd as((Lc & Dv) & En);apply N.ltb_lt in Lc;apply N.eqb_eq in Dv.
destruct(YdHe s _ k v E)as(x & Ex & ->);destruct(YdFv s a0 c _ Lc Ex)as(wa & Ea & Qx);injection Qx as ->.
destruct(Ha _ _ eq_refl Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
set(q:=w2n k/2^w2n c)in *.
pose proof(YaAX ie R s _ _ Ii Rk En(Yaj3 s _ _ _ _(Yadp s _ _ _ Ua)(Y75 s(-WM))))as W.
assert(P2:2^w2n c<>0)by(apply N.pow_nonzero;discriminate).
assert(Kq:w2n k=q*2^w2n c)by(pose proof(N.div_mod(w2n k)(2^w2n c)P2)as D;unfold q;rewrite Dv in D;lia).
assert(Dl:2^w2n c*(w2n wa/2^w2n c)<=w2n wa)by(pose proof(N.div_mod(w2n wa)(2^w2n c)P2);lia).
assert(Bd:w2n wa/2^w2n c*w2n k<=q*w2n wa)by(rewrite Kq;nia).
assert(Wl:w2n(word_lsr wa(w2n c))=w2n wa/2^w2n c)by apply w2n_lsr.
exists(word_lsr wa(w2n c)*k)%w;split;[reflexivity|];unfold lbok.
rewrite YVo by(rewrite Wl;unfold WM in W;change(dimword 64)with 18446744073709551616;nia).
exists 0%Z,(Z.of_N q*a2)%Z;cbn[fst snd];rewrite Y75;split;[reflexivity|split;[exact(Yadp s _ _ _ Ua)|]].
rewrite Wl;nia.
Qed.
Lemma YjAF a c ra:lbres a ra ->lbres(panLang.Shift ast.Lsr a(Const c))(lshc c ra(panLang.Shift ast.Lsr a(Const c))).
Proof.
intros Ha p v A E;unfold lshc in A.
destruct ra as[[la ha]|];[|exact(Yab6 ie s _ p v Ii A E)].
destruct(w2n c<?64)eqn:Lc;[|exact(Yab6 ie s _ p v Ii A E)];injection A as <-;apply N.ltb_lt in Lc.
destruct(YdFv s a c v Lc E)as(wa & Ea & ->).
destruct(Ha _ _ eq_refl Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
assert(P2:2^w2n c<>0)by(apply N.pow_nonzero;discriminate).
assert(Dl:w2n wa/2^w2n c<=w2n wa)by(pose proof(N.div_mod(w2n wa)(2^w2n c)P2);nia).
exists(word_lsr wa(w2n c));split;[reflexivity|];unfold lbok;rewrite w2n_lsr.
exists 0%Z,a2;cbn[fst snd];rewrite Y75;split;[reflexivity|split;[exact Ua|lia]].
Qed.
Ltac afbt A E:=first[exact(Yab6 ie s _ _ _ Ii A E)|lazymatch type of A with context[match ?x with _=>_ end]=>destruct x;afbt A E end].
Lemma YarO:forall e,lbres e(lb e).
Proof.
fix IH 1;intros e p v A E.
destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[lb]in A;try exact(Yab6 ie s _ p v Ii A E).
- injection A as <-;cbn[eval]in E;injection E as <-;exists c;split;[reflexivity|].
exists(Z.of_N(w2n c)),(Z.of_N(w2n c));cbn[fst snd];rewrite Y75;split;[reflexivity|split;[reflexivity|lia]].
- destruct vk;[|exact(Yab6 ie s _ p v Ii A E)].
destruct(iget ie x)as[[lo hi]|]eqn:G;[|discriminate A];injection A as <-.
destruct(Ii x lo hi(YbfX _ _ _ G))as(w & L & _);cbn[eval]in E;rewrite L in E;injection E as <-.
exists w;split;[reflexivity|];exists(Z.of_N(w2n w)),(Z.of_N(w2n w));cbn[fst snd];rewrite(Yagn s x w L);split;[reflexivity|split;[reflexivity|lia]].
- destruct bop;try exact(Yab6 ie s _ p v Ii A E);destruct l as[|a[|b[|c rest]]];try exact(Yab6 ie s _ p v Ii A E).
+ exact(YjnS a b _ _(IH a)(IH b)p v A E).
+ exact(YjAI a b _ _(IH a)(IH b)p v A E).
- destruct pop;destruct l as[|a[|b[|c rest]]];try exact(Yab6 ie s _ p v Ii A E).
2:{ pose proof(IH a)as IHa;pose proof(IH b)as IHb.
destruct b as[k|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf b0 c0| | |].
1:{ destruct a as[k'|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf a0 c0| | |];
try exact(YdEv _ k _ _ IHa(YdHe s _ k)p v A E).
destruct sf;try exact(YdEv _ k _ _ IHa(YdHe s _ k)p v A E).
destruct c0 as[c|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf b0 c0| | |];
try exact(YdEv _ k _ _ IHa(YdHe s _ k)p v A E).
exact(YjvI a0 k c _(IH a0)p v A E). }
all:destruct a as[k|vk2 y2|es2|i2 e3|nm2 fl2|fn2 e3|sh2 e3|e3|e3|bop2 l2|pop2 l2|cm2 e3 e4|sf2 a0 c2| | |];
first[exact(Yab6 ie s _ p v Ii A E)|exact(YdEv _ k _ _ IHb(YjKG s k _)p v A E)]. }
all:afbt A E.
- destruct sf;try exact(Yab6 ie s _ p v Ii A E).
destruct e2 as[c|vk y|es|i e3|nm fl|fn e3|sh e3|e3|e3|bop l|pop l|cm e3 e4|sf e3 e4| | |];try exact(Yab6 ie s _ p v Ii A E).
exact(YjAF e1 c _(IH e1)p v A E).
Qed.
End LBS.
End LB.
 
Lemma cmp_words {F}(s:state 64 F)c a b w:eval s(Cmp c a b)=Some(ValWord w) ->
exists wa wb,eval s a=Some(ValWord wa) /\eval s b=Some(ValWord wb) /\w=(if asm.word_cmp c wa wb then n2w 1 else n2w 0).
Proof.
cbn[eval];destruct(eval s a)as[[[wa]| |]|];try discriminate;destruct(eval s b)as[[[wb]| |]|];try discriminate.
intro E;injection E as <-;exists wa,wb;auto.
Qed.
Lemma one_nz:(n2w 1:word 64)<>n2w 0.
Proof. intro Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q. Qed.
Definition grel(pos:bool)(ie:ienv)(R:list lin)(g:exp 64):list lin:=match g with
| Cmp c a b=>match lb ie R a,lb ie R b with
| Some(la,ha),Some(lb0,hb)=>
let lt:=[ladd(lsub la hb)(lconst 1)]in let ge:=[lsub lb0 ha]in
let nz:=match b with Const k=>if w2n k=?0 then[lsub(lconst 1)ha]else[] |_=>[]end in
match c,pos with
| asm.Lower,true | asm.NotLower,false=>lt
| asm.Lower,false | asm.NotLower,true=>ge
| asm.Equal,true | asm.NotEqual,false=>[lsub la hb;lsub lb0 ha]
| asm.Equal,false | asm.NotEqual,true=>nz
| _,_=>[]end
| _,_=>[]end
| _=>[]end.
Lemma YdxE {F} ie R(s:state 64 F)pos g w:iok ie s ->YYB R s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->
YYB(grel pos ie R g)s.
Proof.
intros Ii Rk G P L I;destruct g as[ | | | | | | | | | | |c a b| | | |];try destruct I.
cbn[grel]in I;destruct(cmp_words s c a b w G)as(wa & wb & Ea & Eb & ->).
destruct(lb ie R a)as[[la ha]|]eqn:Aa;[|destruct I];destruct(lb ie R b)as[[lb0 hb]|]eqn:Ab;[|destruct I].
destruct(YarO ie R s Ii Rk a _ _ Aa Ea)as(xa & Qa & a1 & a2 & La & Ua & Ba);injection Qa as <-;cbn[fst snd]in La,Ua.
destruct(YarO ie R s Ii Rk b _ _ Ab Eb)as(xb & Qb & b1 & b2 & Lb & Ub & Bb);injection Qb as <-;cbn[fst snd]in Lb,Ub.
assert(Cp:pos=asm.word_cmp c wa wb).
{ rewrite P;destruct(asm.word_cmp c wa wb).
- destruct(bool_decide((n2w 1:word 64)=n2w 0))eqn:Q;[apply bool_decide_spec in Q;exfalso;exact(one_nz Q)|reflexivity].
- rewrite(proj2(bool_decide_spec((n2w 0:word 64)=n2w 0))eq_refl);reflexivity. }
clear P G;subst pos.
assert(LT:asm.word_cmp asm.Lower wa wb=true ->exists v,leval s(ladd(lsub la hb)(lconst 1))=Some v /\(v<=0)%Z).
{ intro T;change(word_lo wa wb=true)in T;apply WORD_LO in T;exists(a1-b2+1)%Z;split;[exact(Yaj3 s _ _ _ _(YV8 s _ _ _ _ La Ub)(Y75 s 1))|lia]. }
assert(GE:asm.word_cmp asm.Lower wa wb=false ->exists v,leval s(lsub lb0 ha)=Some v /\(v<=0)%Z).
{ intro T;change(word_lo wa wb=false)in T;assert(N:w2n wb<=w2n wa)by(apply N.nlt_ge;intro Q;rewrite(proj2(WORD_LO wa wb)Q)in T;discriminate T).
exists(b1-a2)%Z;split;[exact(YV8 s _ _ _ _ Lb Ua)|lia]. }
assert(EQ:wa=wb ->forall L,In L[lsub la hb;lsub lb0 ha] ->exists v,leval s L=Some v /\(v<=0)%Z).
{ intros Q L0[<-|[<-|[]]];subst wb;[exists(a1-b2)%Z|exists(b1-a2)%Z];(split;[apply YV8;assumption|lia]). }
assert(NZ:wa<>wb ->forall L,In L(match b with Const k=>if w2n k=?0 then[lsub(lconst 1)ha]else[] |_=>[]end) ->exists v,leval s L=Some v /\(v<=0)%Z).
{ intros Q L0 I0;destruct b as[k| | | | | | | | | | | | | | |];try destruct I0;destruct(w2n k=?0)eqn:K;[|destruct I0].
destruct I0 as[<-|[]];apply N.eqb_eq in K;cbn[eval]in Eb;injection Eb as ->.
assert(Ne:w2n wa<>0)by(intro Z0;apply Q;apply w2n_11;rewrite Z0,K;reflexivity).
exists(1-a2)%Z;split;[exact(YV8 s _ _ _ _(Y75 s 1)Ua)|lia]. }
destruct c;cbn[asm.word_cmp]in I|-*.
- destruct(bool_decide(wa=wb))eqn:Q;cbn in I.
+ exact(EQ(proj1(bool_decide_spec _)Q)L I).
+ exact(NZ(fun E=>ltac:(rewrite(proj2(bool_decide_spec _)E)in Q;discriminate Q))L I).
- destruct(word_lo wa wb)eqn:T;cbn in I;destruct I as[<-|[]];[exact(LT T)|exact(GE T)].
- first[destruct I|destruct(word_lt wa wb);destruct I].
- first[destruct I|destruct(bool_decide((wa && wb)%w=n2w 0));destruct I].
- destruct(bool_decide(wa=wb))eqn:Q;cbn in I.
+ exact(EQ(proj1(bool_decide_spec _)Q)L I).
+ exact(NZ(fun E=>ltac:(rewrite(proj2(bool_decide_spec _)E)in Q;discriminate Q))L I).
- destruct(word_lo wa wb)eqn:T;cbn in I;destruct I as[<-|[]];[exact(LT T)|exact(GE T)].
- first[destruct I|destruct(word_lt wa wb);destruct I].
- first[destruct I|destruct(bool_decide((wa && wb)%w=n2w 0));destruct I].
Qed.
 
Definition memv(y:varname)(L:lin):bool:=existsb(fun t=>bool_decide(fst t=y))(snd L).
Lemma YjEN y k L:memv y(lscale k L)=memv y L.
Proof. unfold memv,lscale;cbn[snd];induction(snd L)as[|[x a]r IH];cbn;[reflexivity|rewrite IH;reflexivity]. Qed.
Lemma YjEM y A B:memv y(ladd A B)=memv y A || memv y B.
Proof. unfold memv,ladd;cbn[snd];apply existsb_app. Qed.
Lemma Ygoo y A B:memv y A=false ->memv y B=false ->memv y(lsub A B)=false.
Proof. intros MA MB;unfold lsub;rewrite YjEM,YjEN,MA,MB;reflexivity. Qed.
Lemma YjAJ {F}(s u:state 64 F)ts:(forall k,In k(map fst ts) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->lterm u ts=lterm s ts.
Proof.
induction ts as[|[x a]r IH];intro K;[reflexivity|];cbn[lterm].
rewrite(K x(or_introl eq_refl)),IH by(intros k I;exact(K k(or_intror I)));reflexivity.
Qed.
Lemma YaWF {F}(s u:state 64 F)L:(forall k,In k(map fst(snd L)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->leval u L=leval s L.
Proof. intro K;unfold leval;rewrite(YjAJ s u _ K);reflexivity. Qed.
Lemma Yb3E y L k:memv y L=false ->In k(map fst(snd L)) ->y<>k.
Proof.
intros M I Q;subst k;apply in_map_iff in I as([x a] & Eq & I);cbn in Eq;subst x.
assert(T:memv y L=true)by(apply existsb_exists;exists(y,a);split;[exact I|apply bool_decide_spec;reflexivity]).
rewrite T in M;discriminate M.
Qed.
Lemma Ycq9 {F}(s:state 64 F)y v L:memv y L=false ->leval(set_var y v s)L=leval s L.
Proof. intro M;apply YaWF;intros k I;apply YgK;exact(Yb3E y L k M I). Qed.
Definition lkeep(pr:varname->bool)(L:lin):bool:=forallb pr(map fst(snd L)).
Lemma Ycq8 {F}(s u:state 64 F)pr L:lkeep pr L=true ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->leval u L=leval s L.
Proof. intros P K;apply YaWF;intros k I;apply K;unfold lkeep in P;rewrite forallb_forall in P;exact(P k I). Qed.
 
Definition rmE:=list(varname*lin).
Definition okRm {F} H(rm:rmE)(s:state 64 F):=forall x L px,In(x,L)rm ->FLOOKUP(locals s)x=Some(ValWord px) ->
exists v,leval s L=Some v /\(Z.of_N(w2n px)+v<=Z.of_N H)%Z.
Definition Yb9H(env:renv)(rm:rmE)(x:varname):list lin:=
map(fun e=>lconst(Z.of_N(snd e)))(filter(fun e=>bool_decide(fst e=x))env) ++ map snd(filter(fun e=>bool_decide(fst e=x))rm).
Lemma Ye2Q {F} H env rm(s:state 64 F)x L px:okH H env s ->okRm H rm s ->In L(Yb9H env rm x) ->FLOOKUP(locals s)x=Some(ValWord px) ->
exists v,leval s L=Some v /\(Z.of_N(w2n px)+v<=Z.of_N H)%Z.
Proof.
intros O Om I Lx;unfold Yb9H in I;apply in_app_or in I as[I|I];apply in_map_iff in I as([x' c] & <- & I);apply filter_In in I as(I & B);
apply bool_decide_spec in B;cbn in B;subst x'.
- exists(Z.of_N c);rewrite Y75;split;[reflexivity|];pose proof(O x c px I Lx);lia.
- exact(Om x c px I Lx).
Qed.
Definition pdec(e:exp 64):option(varname*exp 64):=match e with
| Var Local x=>Some(x,Const(n2w 0)) | Op asm.Add[Var Local x;o]=>Some(x,o) |_=>None end.
Lemma Ycvz {F}(s:state 64 F)e x o d:pdec e=Some(x,o) ->eval s e=Some(ValWord d) ->
exists px ov,FLOOKUP(locals s)x=Some(ValWord px) /\eval s o=Some(ValWord ov) /\d=(px+ov)%w.
Proof.
intros P E;destruct e as[ |vk y| | | | | | | |bop l| | | | | |];cbn in P;try discriminate P.
- destruct vk;[|discriminate P];injection P as <- <-;cbn[eval]in E;exists d,(n2w 0);split;[exact E|split;[reflexivity|]].
rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct bop;try discriminate P;destruct l as[|a[|b[|c rest]]];try discriminate P;
destruct a as[ |vk y| | | | | | | | | | | | | |];try discriminate P;destruct vk;try discriminate P;injection P as <- <-.
destruct(YHu s _ _ _ E)as(px & ov & Ex & Eo & Q);injection Q as ->;cbn[eval]in Ex.
exists px,ov;auto.
Qed.
Lemma Ycm7(px ov:word 64)(H:N)(lx uo n:Z):H<dimword 64 ->(Z.of_N(w2n px)+lx<=Z.of_N H)%Z ->(Z.of_N(w2n ov)<=uo)%Z ->(uo+n-lx<=0)%Z ->(0<=n)%Z ->
w2n(px+ov)%w=w2n px+w2n ov /\(Z.of_N(w2n(px+ov)%w)+n<=Z.of_N H)%Z.
Proof. intros Hd A B C D;assert(W:w2n px+w2n ov<dimword 64)by lia;rewrite(wadd px ov W);split;[reflexivity|lia]. Qed.
Section Rooms.
Variable env:renv.
Variable rm:rmE.
Variable ie:ienv.
Variable R:list lin.
Definition pokR(de:exp 64)(n:Z):bool:=match pdec de with
| Some(x,o)=>match lb ie R o with Some(_,Uo)=>existsb(fun Lx=>ent ie R(ladd(lsub Uo Lx)(lconst n)))(Yb9H env rm x) |None=>false end |None=>false end.
Lemma pokR_sound {F} H(s:state 64 F)de n d:H<dimword 64 ->okH H env s ->okRm H rm s ->iok ie s ->YYB R s ->pokR de n=true ->(0<=n)%Z ->
eval s de=Some(ValWord d) ->(Z.of_N(w2n d)+n<=Z.of_N H)%Z.
Proof.
intros Hd O Om Ii Rk P Np E;unfold pokR in P;destruct(pdec de)as[[x o]|]eqn:Pd;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx & I & En).
destruct(Ycvz s de x o d Pd E)as(px & ov & Lx' & Eo & ->).
destruct(Ye2Q H env rm s x Lx px O Om I Lx')as(vx & Ex & Bx).
destruct(YarO ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
pose proof(YaAX ie R s _ _ Ii Rk En(Yaj3 s _ _ _ _(YV8 s _ _ _ _ Ub Ex)(Y75 s n)))as W.
exact(proj2(Ycm7 px ov H vx b n Hd Bx(proj2 Bo)ltac:(lia)Np)).
Qed.
 
Definition drm(y:varname)(e:exp 64):rmE:=match pdec e with
| Some(x,o)=>if bool_decide(x=y)then[]else match lb ie R o with
| Some(_,Uo)=>if memv y Uo then[]else flat_map(fun Lx=>if negb(memv y Lx) && ent ie R(lsub Uo Lx)then[(y,lsub Lx Uo)]else[])(Yb9H env rm x)
| None=>[]end
| None=>[]end.
Lemma Yiyu {F} H(s:state 64 F)y e val:H<dimword 64 ->okH H env s ->okRm H rm s ->iok ie s ->YYB R s ->eval s e=Some val ->
okRm H(drm y e)(set_var y val s).
Proof.
intros Hd O Om Ii Rk E x L px I Lx;unfold drm in I;destruct(pdec e)as[[x0 o]|]eqn:Pd;[|destruct I].
destruct(bool_decide(x0=y))eqn:Xy;[destruct I|];assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xy;discriminate Xy).
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|destruct I];destruct(memv y Uo)eqn:My;[destruct I|].
apply in_flat_map in I as(L0 & I0 & I);destruct(negb(memv y L0) && ent ie R(lsub Uo L0))eqn:C;[|destruct I].
destruct I as[Eq|[]];injection Eq as <- <-;apply andb_true_iff in C as(M0 & En);apply negb_true_iff in M0.
rewrite Yni in Lx;injection Lx as ->.
destruct(Ycvz s e x0 o px Pd E)as(p0 & ov & Lx0 & Eo & Qd).
destruct(Ye2Q H env rm s x0 L0 p0 O Om I0 Lx0)as(vx & Ex & Bx).
destruct(YarO ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
pose proof(YaAX ie R s _ _ Ii Rk En(YV8 s _ _ _ _ Ub Ex))as W.
destruct(Ycm7 p0 ov H vx b 0 Hd Bx(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad & _).
exists(vx-b)%Z;split;[|rewrite Qd,Ad;lia].
assert(Ml:memv y(lsub L0 Uo)=false)by exact(Ygoo y L0 Uo M0 My).
rewrite(Ycq9 s y _ _ Ml);exact(YV8 s _ _ _ _ Ex Ub).
Qed.
End Rooms.
 
Definition drel(y:varname)(e:exp 64)(ie:ienv)(R:list lin):list lin:=
(match lb ie R e with Some(L,U)=>if memv y L || memv y U then[]else[lsub(lx y)U;lsub L(lx y)] |None=>[]end) ++
(match e with panLang.Shift ast.Lsr a(Const c)=>match lb ie R a with
| Some(La,Ua)=>if(w2n c<?64) && negb(memv y La || memv y Ua)then
let m:=Z.of_N(2^w2n c)in[lsub(lscale m(lx y))Ua;ladd(lsub La(lscale m(lx y)))(lconst(1-m))]else[]
| None=>[]end |_=>[]end).
Lemma YfRU {F} ie R(s:state 64 F)y e val:iok ie s ->YYB R s ->eval s e=Some val ->YYB(drel y e ie R)(set_var y val s).
Proof.
intros Ii Rk E L I;unfold drel in I;apply in_app_or in I as[I|I].
- destruct(lb ie R e)as[[Lf Uf]|]eqn:Lb;[|destruct I];destruct(memv y Lf || memv y Uf)eqn:M;[destruct I|];apply orb_false_iff in M as(ML & MU).
destruct(YarO ie R s Ii Rk e _ _ Lb E)as(w & -> & a & b & La & Ua & Bw);cbn[fst snd]in La,Ua.
pose proof(Yagn(set_var y(ValWord w)s)y w(Yni s y _))as Ly.
rewrite<-(Ycq9 s y(ValWord w)_ ML)in La;rewrite<-(Ycq9 s y(ValWord w)_ MU)in Ua.
destruct I as[<-|[<-|[]]];[exists(Z.of_N(w2n w)-b)%Z|exists(a-Z.of_N(w2n w))%Z];(split;[apply YV8;assumption|lia]).
- destruct e as[ | | | | | | | | | | | |sf a c0| | |];try destruct I;destruct sf;try destruct I;
destruct c0 as[c| | | | | | | | | | | | | | |];try destruct I.
destruct(lb ie R a)as[[La Ua]|]eqn:Lb;[|destruct I];destruct((w2n c<?64) && negb(memv y La || memv y Ua))eqn:C;[|destruct I].
apply andb_true_iff in C as(Lc & M);apply N.ltb_lt in Lc;apply negb_true_iff,orb_false_iff in M as(ML & MU).
destruct(YdFv s a c val Lc E)as(wa & Ea & ->).
destruct(YarO ie R s Ii Rk a _ _ Lb Ea)as(x & Q & a1 & b1 & La' & Ua' & Bw);injection Q as <-;cbn[fst snd]in La',Ua'.
set(u:=set_var y(ValWord(word_lsr wa(w2n c)))s).
pose proof(Yagn u y _(Yni s y _))as Ly;rewrite w2n_lsr in Ly.
rewrite<-(Ycq9 s y(ValWord(word_lsr wa(w2n c)))_ ML)in La';rewrite<-(Ycq9 s y(ValWord(word_lsr wa(w2n c)))_ MU)in Ua';fold u in La',Ua'.
assert(P2:2^w2n c<>0)by(apply N.pow_nonzero;discriminate).
pose proof(N.div_mod(w2n wa)(2^w2n c)P2)as D;pose proof(N.mod_lt(w2n wa)(2^w2n c)P2)as Ml.
set(m:=Z.of_N(2^w2n c))in *;set(qq:=w2n wa/2^w2n c)in *.
destruct I as[<-|[<-|[]]].
+ exists(m*Z.of_N qq-b1)%Z;split;[exact(YV8 u _ _ _ _(Yadp u m _ _ Ly)Ua')|unfold m;lia].
+ exists(a1-m*Z.of_N qq+(1-m))%Z;split;[exact(Yaj3 u _ _ _ _(YV8 u _ _ _ _ La'(Yadp u m _ _ Ly))(Y75 u _))|unfold m;lia].
Qed.
 
Definition plin:=(Z*list(nat*Z))%type.
Fixpoint pvt(vs:list(panSem.v 64))(ts:list(nat*Z)):option Z:=match ts with[]=>Some 0%Z
|(i,a)::r=>match nth_error vs i,pvt vs r with Some(Val(Word w)),Some t=>Some(a*Z.of_N(w2n w)+t)%Z |_,_=>None end end.
Definition pval(P:plin)(vs:list(panSem.v 64)):option Z:=option_map(Z.add(fst P))(pvt vs(snd P)).
Section PSub.
Variable ie:ienv.
Variable R:list lin.
Variable args:list(exp 64).
Fixpoint psubt(up:bool)(ts:list(nat*Z)):option lin:=match ts with[]=>Some(lconst 0)
|(i,a)::r=>match nth_error args i with
| Some e=>match lb ie R e,psubt up r with Some(L,U),Some T=>Some(ladd(lscale a(if Bool.eqb up(0<=?a)%Z then U else L))T) |_,_=>None end
| None=>None end end.
Definition psub(up:bool)(P:plin):option lin:=option_map(ladd(lconst(fst P)))(psubt up(snd P)).
Lemma Ykjz {F}(s:state 64 F)vs up ts T:iok ie s ->YYB R s ->extra.OPT_MMAP(eval s)args=Some vs ->psubt up ts=Some T ->
exists pv t,pvt vs ts=Some pv /\leval s T=Some t /\(if up then pv<=t else t<=pv)%Z.
Proof.
intros Ii Rk Av;revert T;induction ts as[|[i a]r IH];intros T P;cbn[psubt pvt]in *.
- injection P as <-;exists 0%Z,0%Z;rewrite Y75;split;[reflexivity|split;[reflexivity|destruct up;lia]].
- destruct(nth_error args i)as[e|]eqn:Ni;[|discriminate P];destruct(lb ie R e)as[[L U]|]eqn:Lb;[|discriminate P].
destruct(psubt up r)as[T0|];[|discriminate P];injection P as <-.
destruct(IH T0 eq_refl)as(pv & t & Pv & Et & Bt).
destruct(mmap_nth _ _ _ i e Av Ni)as(v & Nv & Ev).
destruct(YarO ie R s Ii Rk e _ _ Lb Ev)as(w & -> & l & u & El & Eu & Bw);cbn[fst snd]in El,Eu.
rewrite Nv,Pv;exists(a*Z.of_N(w2n w)+pv)%Z.
destruct up,(0<=?a)%Z eqn:Sa;cbn[Bool.eqb];
[exists(a*u+t)%Z|exists(a*l+t)%Z|exists(a*l+t)%Z|exists(a*u+t)%Z];
(split;[reflexivity|split;[apply Yaj3;[apply Yadp|];assumption|]]);
[apply Z.leb_le in Sa|apply Z.leb_gt in Sa|apply Z.leb_le in Sa|apply Z.leb_gt in Sa];nia.
Qed.
Lemma Ycwx {F}(s:state 64 F)vs up P T:iok ie s ->YYB R s ->extra.OPT_MMAP(eval s)args=Some vs ->psub up P=Some T ->
exists pv t,pval P vs=Some pv /\leval s T=Some t /\(if up then pv<=t else t<=pv)%Z.
Proof.
intros Ii Rk Av P0;unfold psub in P0;destruct(psubt up(snd P))as[T0|]eqn:Ps;[|discriminate P0];injection P0 as <-.
destruct(Ykjz s vs up _ T0 Ii Rk Av Ps)as(pv & t & Pv & Et & Bt).
exists(fst P+pv)%Z,(fst P+t)%Z;unfold pval;rewrite Pv;split;[reflexivity|split;[|destruct up;lia]].
exact(Yaj3 s _ _ _ _(Y75 s _)Et).
Qed.
End PSub.
Definition YQT(H:N)(jp:nat*plin)(vs:list(panSem.v 64)):=forall p,nth_error vs(fst jp)=Some(ValWord p) ->
exists pv,pval(snd jp)vs=Some pv /\(Z.of_N(w2n p)+pv<=Z.of_N H)%Z.
Definition Ybww(P:plin)(vs:list(panSem.v 64)):=exists pv,pval P vs=Some pv /\(pv<=0)%Z.
Definition prelok(env:renv)(rm:rmE)(ie:ienv)(R:list lin)(args:list(exp 64))(jp:nat*plin):bool:=match nth_error args(fst jp)with
| Some e=>match pdec e,psub ie R args true(snd jp)with
| Some(x,o),Some U=>match lb ie R o with
| Some(_,Uo)=>existsb(fun Lx=>ent ie R(lsub Uo Lx) && ent ie R(lsub(ladd Uo U)Lx))(Yb9H env rm x) |None=>false end
| _,_=>false end
| None=>false end.
Definition prrok(ie:ienv)(R:list lin)(args:list(exp 64))(P:plin):bool:=match psub ie R args true P with Some U=>ent ie R U |None=>false end.
Lemma Ykel {F} H env rm ie R(s:state 64 F)args vs jp:H<dimword 64 ->okH H env s ->okRm H rm s ->iok ie s ->YYB R s ->
extra.OPT_MMAP(eval s)args=Some vs ->prelok env rm ie R args jp=true ->YQT H jp vs.
Proof.
intros Hd O Om Ii Rk Av P p Np;unfold prelok in P;destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P].
destruct(pdec e)as[[x o]|]eqn:Pd;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx & I & C);apply andb_true_iff in C as(E1 & E2).
destruct(mmap_nth _ _ _ _ e Av Ne)as(v & Nv & Ev);rewrite Np in Nv;injection Nv as <-.
destruct(Ycvz s e x o p Pd Ev)as(px & ov & Lx' & Eo & ->).
destruct(Ye2Q H env rm s x Lx px O Om I Lx')as(vx & Ex & Bx).
destruct(YarO ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
destruct(Ycwx ie R args s vs true _ U Ii Rk Av Ps)as(pv & u & Pv & Eu & Bu).
pose proof(YaAX ie R s _ _ Ii Rk E1(YV8 s _ _ _ _ Ub Ex))as W1.
pose proof(YaAX ie R s _ _ Ii Rk E2(YV8 s _ _ _ _(Yaj3 s _ _ _ _ Ub Eu)Ex))as W2.
destruct(Ycm7 px ov H vx b 0 Hd Bx(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad & _).
exists pv;split;[exact Pv|rewrite Ad;lia].
Qed.
Lemma YgHG {F} ie R(s:state 64 F)args vs P:iok ie s ->YYB R s ->extra.OPT_MMAP(eval s)args=Some vs ->prrok ie R args P=true ->Ybww P vs.
Proof.
intros Ii Rk Av C;unfold prrok in C;destruct(psub ie R args true P)as[U|]eqn:Ps;[|discriminate C].
destruct(Ycwx ie R args s vs true P U Ii Rk Av Ps)as(pv & u & Pv & Eu & Bu).
pose proof(YaAX ie R s U u Ii Rk C Eu);exists pv;split;[exact Pv|lia].
Qed.
 
Definition YgZL(y:varname)(ie:ienv)(R:list lin)(args:list(exp 64))(rr:list(plin*Z)):list lin:=
flat_map(fun pb=>match psub ie R args false(fst pb)with Some Lp=>if memv y Lp then[]else[ladd Lp(lscale(snd pb)(lx y))] |None=>[]end)rr.
Lemma Yc7s {F} ie R(s:state 64 F)args vs y rr(u:state 64 F):iok ie s ->YYB R s ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall pb,In pb rr ->exists w pv,FLOOKUP(locals u)y=Some(ValWord w) /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z) ->
(forall k,k<>y ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->YYB(YgZL y ie R args rr)u.
Proof.
intros Ii Rk Av Hr K L I;apply in_flat_map in I as(pb & Ipb & I).
destruct(psub ie R args false(fst pb))as[Lp|]eqn:Ps;[|destruct I];destruct(memv y Lp)eqn:M;[destruct I|];destruct I as[<-|[]].
destruct(Ycwx ie R args s vs false _ Lp Ii Rk Av Ps)as(pv & t & Pv & Et & Bt).
destruct(Hr pb Ipb)as(w & pv' & Ly & Pv' & B);rewrite Pv in Pv';injection Pv' as <-.
assert(Et':leval u Lp=Some t)by(rewrite(YaWF s u Lp(fun k I=>K k(fun Q=>Yb3E y Lp k M I(eq_sym Q))));exact Et).
exists(t+snd pb*Z.of_N(w2n w))%Z;split;[exact(Yaj3 u _ _ _ _ Et'(Yadp u _ _ _(Yagn u y w Ly)))|nia].
Qed.
End LinRel.

Module QCj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU QB1 QC1 LinDom LinRel Qab QaC QDe QaY Qrr QdP.
Local Opaque Yi guestAst evaluate.
 
Definition lrE:=(rmE*list lin)%type.
Definition okR {F} H(lr:lrE)(s:state 64 F):=okRm H(fst lr)s /\YYB(snd lr)s.
Definition ckR(pr:varname->bool)(lr:lrE):lrE:=(filter(fun e=>pr(fst e) && lkeep pr(snd e))(fst lr),filter(lkeep pr)(snd lr)).
Lemma okR_keep {F} H lr pr(s u:state 64 F):okR H lr s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okR H(ckR pr lr)u.
Proof.
intros(Om & Rk)K;split.
- intros x L px I Lx;cbn[fst ckR]in I;apply filter_In in I as(I & P);apply andb_true_iff in P as(Px & PL).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v & Ev & B);exists v;split;[rewrite(Ycq8 s u pr L PL K);exact Ev|exact B].
- intros L I;cbn[snd ckR]in I;apply filter_In in I as(I & P);destruct(Rk L I)as(v & Ev & B);exists v;split;[rewrite(Ycq8 s u pr L P K);exact Ev|exact B].
Qed.
Lemma filter_idem {A}(f:A->bool)l:filter f(filter f l)=filter f l.
Proof. induction l as[|a r IH];cbn;[reflexivity|];destruct(f a)eqn:E;cbn;[rewrite E,IH|rewrite IH];reflexivity. Qed.
Lemma ckR_idem pr lr:ckR pr(ckR pr lr)=ckR pr lr.
Proof. unfold ckR;cbn[fst snd];rewrite !filter_idem;reflexivity. Qed.
Lemma okR_same {F} H lr(s u:state 64 F):locals u=locals s ->okR H lr s ->okR H lr u.
Proof.
intros Q(Om & Rk);split.
- intros x L px I Lx;rewrite Q in Lx;destruct(Om x L px I Lx)as(v & Ev & B);exists v;split;[rewrite(YaWF s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
- intros L I;destruct(Rk L I)as(v & Ev & B);exists v;split;[rewrite(YaWF s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
Qed.
Lemma okR_nil {F} H(s:state 64 F):okR H([],[])s.
Proof. split;[intros x L px[]|intros L[]]. Qed.
Lemma Ya8Q {F} A B(s:state 64 F):YYB A s ->YYB B s ->YYB(A++B)s.
Proof. intros RA RB L I;apply in_app_or in I as[I|I];[exact(RA L I)|exact(RB L I)]. Qed.
Definition gaddR(pos:bool)(ie:ienv)(g:exp 64)(lr:lrE):lrE:=(fst lr,grel pos ie(snd lr)g++snd lr).
Lemma gaddR_ok {F} H ie lr(s:state 64 F)pos g w:iok ie s ->okR H lr s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->okR H(gaddR pos ie g lr)s.
Proof. intros Ii(Om & Rk)G P;split;[exact Om|exact(Ya8Q _ _ s(YdxE ie(snd lr)s pos g w Ii Rk G P)Rk)]. Qed.
Definition decR(y:varname)(e:exp 64)(env:renv)(ie:ienv)(lr:lrE):lrE:=
let b:=ckR(neqv y)lr in(drm env(fst lr)ie(snd lr)y e++fst b,drel y e ie(snd lr)++snd b).
Lemma okRm_app {F} H A B(s:state 64 F):okRm H A s ->okRm H B s ->okRm H(A++B)s.
Proof. intros RA RB x L px I;apply in_app_or in I as[I|I];[exact(RA x L px I)|exact(RB x L px I)]. Qed.
Lemma decR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->okH H env s ->iok ie s ->okR H lr s ->eval s e=Some val ->
okR H(decR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii(Om & Rk)E;pose proof(okR_keep H lr(neqv y)s(set_var y val s)(conj Om Rk)(fun k K=>YgK s y val k(Yru y k K)))as(Om' & Rk').
split;[exact(okRm_app H _ _ _(Yiyu env(fst lr)ie(snd lr)H s y e val Hd O Om Ii Rk E)Om')|exact(Ya8Q _ _ _(YfRU ie(snd lr)s y e val Ii Rk E)Rk')].
Qed.
 
Definition lbi(ie:ienv)(R:list lin)(e:exp 64):option(N*N):=match lb ie R e with
| Some(L,U)=>match lmin ie L,lmax ie U with Some lo,Some hi=>Some(Z.to_N lo,Z.to_N hi) |_,_=>None end |None=>None end.
Lemma YcqW {F} ie R(s:state 64 F)e lo hi v:iok ie s ->YYB R s ->lbi ie R e=Some(lo,hi) ->eval s e=Some v ->exists w,v=ValWord w /\lo<=w2n w<=hi.
Proof.
intros Ii Rk B E;unfold lbi in B;destruct(lb ie R e)as[[L U]|]eqn:Lb;[|discriminate B].
destruct(lmin ie L)as[l|]eqn:Ml;[|discriminate B];destruct(lmax ie U)as[h|]eqn:Mh;[|discriminate B];injection B as <- <-.
destruct(YarO ie R s Ii Rk e _ _ Lb E)as(w & -> & a & b & La & Ub & Bw);cbn[fst snd]in La,Ub.
destruct(YjvH ie s L l Ii Ml)as(a' & La' & Ba);rewrite La in La';injection La' as <-.
destruct(YdEu ie s U h Ii Mh)as(b' & Ub' & Bb);rewrite Ub in Ub';injection Ub' as <-.
exists w;split;[reflexivity|lia].
Qed.
Definition iassignR(ie:ienv)(R:list lin)(y:varname)(e:exp 64):ienv:=match xval ie e,aev ie[]e with
| None,None=>match lbi ie R e with Some b=>iset ie y b |None=>iassignA ie y e end |_,_=>iassignA ie y e end.
Lemma iassignR_ok {F}(s:state 64 F)y e val ie R:iok ie s ->YYB R s ->eval s e=Some val ->iok(iassignR ie R y e)(set_var y val s).
Proof.
intros Ii Rk E;unfold iassignR.
destruct(xval ie e),(aev ie[]e);try exact(iassignA_ok(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)s y e val ie Ii E).
destruct(lbi ie R e)as[[lo hi]|]eqn:B;[|exact(iassignA_ok(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)s y e val ie Ii E)].
destruct(YcqW ie R s e lo hi val Ii Rk B E)as(w & -> & Bw);exact(YaWm y(lo,hi)ie s w Ii Bw).
Qed.
 
Definition postR(ie:ienv)(p:prog 64)(lr:lrE):lrE:=let K:=fun k=>keeps_local k p in let b:=ckR K lr in match p with
| If g a _=>if exitsS(refT[]g ie)a then(fst b,filter(lkeep K)(grel false ie(snd lr)g)++snd b)else b
| _=>b end.
Lemma postR_ok {F} H ie lr p(s t:state 64 F):iok ie s ->okR H lr s ->evaluate(p,s)=(None,t) ->okR H(postR ie p lr)t.
Proof.
intros Ii OR E;assert(Kp:forall k,keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k)by(intros k K;exact(YeV k(p,s)K None t E(or_introl eq_refl))).
pose proof(okR_keep H lr _ s t OR Kp)as Df.
destruct p;try exact Df;cbn[postR].
destruct(exitsS(refT[]e ie)p1)eqn:X;[|exact Df].
assert(G0:eval s e=Some(ValWord(n2w 0))).
{ pose proof E as E';rewrite evaluate_eqn in E';cbn[evaluate_body]in E';rewrite ?fix_clock_evaluate in E'.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E'.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok[]e ie s w Ii(Yr1 s)G Nz)E').
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;reflexivity. }
destruct OR as(Om & Rk);destruct Df as(Om' & Rk');split;[exact Om'|].
apply Ya8Q;[|exact Rk'].
pose proof(YdxE ie(snd lr)s false e(n2w 0)Ii Rk G0 ltac:(rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity))as Gr.
intros L I;apply filter_In in I as(I & Pk);destruct(Gr L I)as(v & Ev & B);exists v;split;[rewrite(Ycq8 s t _ L Pk Kp);exact Ev|exact B].
Qed.
Definition ptrans(f:funname)(P:plin):lin:=(fst P,map(fun t=>(pname f(fst t),snd t))(snd P)).
Section ProvR.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Definition iargR(ie:ienv)(R:list lin)(args:list(exp 64))(jb:nat*(N*N)):bool:=match nth_error args(fst jb)with
| Some x=>match lbi ie R x with Some(l,h)=>(fst(snd jb)<=?l) &&(h<=?snd(snd jb)) |None=>false end |None=>false end.
Definition altokR(env ix:renv)(ie:ienv)(R:list lin)(args:list(exp 64))(al:list(nat*N)*list(nat*(N*N))):bool:=
forallb(fun jr=>match nth_error args(fst jr)with Some e=>YNq stat env(ixi ie++ix)(csub ie e)(snd jr) |None=>false end)(fst al) &&
forallb(iargR ie R args)(snd al).
Definition prelokS(env ix:renv)(ie:ienv)(R:list lin)(args:list(exp 64))(jp:nat*plin):bool:=match nth_error args(fst jp),psub ie R args true(snd jp)with
| Some e,Some U=>match lmax ie U with Some c=>YNq stat env(ixi ie++ix)(csub ie e)(Z.to_N c) |None=>false end |_,_=>false end.
Definition cokR(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(f:funname)(args:list(exp 64)):bool:=
(if isW f then true else inS f && existsb(altokR env ix ie(snd lr)args)(alts f)) &&
forallb(fun jp=>prelok env(fst lr)ie(snd lr)args jp || prelokS env ix ie(snd lr)args jp)(prel f) && forallb(prrok ie(snd lr)args)(prr f).
Definition cbdcR(y f:funname)(args:list(exp 64))(env:renv)(ie:ienv)(lr:lrE):lrE:=
let b:=ckR(neqv y)lr in
let am:=if bool_decide(f=strlit "alloc")then match args with
| [a]=>match lb ie(snd lr)a with Some(La,_)=>if memv y La then[]else[(y,La)] |None=>[]end |_=>[]end else[]in
(am++fst b,YgZL y ie(snd lr)args(rrel f)++snd b).
Fixpoint chkR(se:senv)(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkR se env lr ix ie a &&(exitsS ie a ||
chkR se(ck(fun k=>keeps_local k a)env)(postR ie a lr)(ck(fun k=>keeps_local k a)ix)(postS ie a)b)
| If g a b=>match gdec ie g with Some true=>chkR se env(gaddR true ie g lr)ix(refT[]g ie)a |Some false=>chkR se env(gaddR false ie g lr)ix(refFS g ie)b
|None=>chkR se env(gaddR true ie g lr)ix(refT[]g ie)a && chkR se env(gaddR false ie g lr)ix(refFS g ie)b end
| While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with
| Some J=>chkR se(ck(fun k=>keeps_local k b)env)(gaddR true J g(ckR(fun k=>keeps_local k b)lr))(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b |None=>false end
| Dec y sh e b=>chkR((y,sh)::se)(decI stat y e env ie)(decR y e env ie lr)(ck(neqv y)ix)(iassignR ie(snd lr)y e)b
| DecCall y sh f args b=>cokR env lr ix ie f args && chkR((y,sh)::se)(cbdcA y f args env ie)(cbdcR y f args env ie lr)(ck(neqv y)ix)
(match rets f args ie with Some bd=>iset ie y bd |None=>ikill y ie end)b
| panLang.Call o f args=>cokR env lr ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkR(srem key se)(ck(neqv key)env)(ckR(neqv key)lr)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>pokA stat env ix ie de(8*n) || pokR env(fst lr)ie(snd lr)de(Z.of_N(8*n)) |None=>false end end
| StoreByte de _=>pokA stat env ix ie de 1 || pokR env(fst lr)ie(snd lr)de 1
| _=>true end.
Definition lr0(f:funname):lrE:=(map(fun jp=>(pname f(fst jp),ptrans f(snd jp)))(prel f),map(ptrans f)(prr f)).
Definition fcheckR(f:funname):bool:=match FLOOKUP Yi f with
| Some(ps,(bd,_))=>forallb(fun jp=>Nat.ltb(fst jp)(length ps) && forallb(fun t=>Nat.ltb(fst t)(length ps))(snd(snd jp)))(prel f) &&
forallb(fun P=>forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P))(prr f) &&
forallb(fun al=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(fst al) && forallb(fun jb=>Nat.ltb(fst jb)(length ps))(snd al) &&
chkR ps(env0(fun _=>fst al)f)(lr0 f)[] (ie0A al f)bd)(alts f) |None=>false end.
End ProvR.
Section ProvR2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Lemma cokR_of se env lr ix ie q f args:chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true ->YJ q f args ->cokR isW alts inS stat prel prr env lr ix ie f args=true.
Proof. intros A Here;destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[chkR]in A;apply andb_true_iff in A;tauto. Qed.
Lemma prelokS_sound {F} H env ix ie R(s:state 64 F)args vs jp:H<dimword 64 ->okH H env s ->okIx ix s ->iok ie s ->YYB R s ->okG H stat s ->
extra.OPT_MMAP(eval s)args=Some vs ->prelokS stat env ix ie R args jp=true ->YQT H jp vs.
Proof.
intros Hd O Oi Ii Rk Og Av P p Np;unfold prelokS in P.
destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lmax ie U)as[c|]eqn:Mx;[|discriminate P].
destruct(mmap_nth _ _ _ _ e Av Ne)as(v & Nv & Ev);rewrite Np in Nv;injection Nv as <-.
pose proof(Yaxy(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)stat H env(ixi ie++ix)s(csub ie e)(Z.to_N c)p Hd O
(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og P(YbFa ie s e _ Ii Ev))as B.
destruct(Ycwx ie R args s vs true _ U Ii Rk Av Ps)as(pv & t & Pv & Et & Bt).
destruct(YdEu ie s U c Ii Mx)as(t' & Et' & Bc);rewrite Et in Et';injection Et' as <-.
exists pv;split;[exact Pv|lia].
Qed.
Lemma cokR_req {F} H env lr ix ie(s:state 64 F)f args vs:H<dimword 64 ->okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->
cokR isW alts inS stat prel prr env lr ix ie f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->YQT H jp vs) /\(forall P,In P(prr f) ->Ybww P vs).
Proof.
intros Hd O(Om & Rk)Oi Ii Og C Av;unfold cokR in C;apply andb_true_iff in C as(C & Cr);apply andb_true_iff in C as(_ & Cp).
rewrite forallb_forall in Cp,Cr;split.
- intros jp I;pose proof(Cp jp I)as P0;apply orb_true_iff in P0 as[P|P].
+ exact(Ykel H env(fst lr)ie(snd lr)s args vs jp Hd O Om Ii Rk Av P).
+ exact(prelokS_sound H env ix ie(snd lr)s args vs jp Hd O Oi Ii Rk Og Av P).
- intros P I;exact(YgHG ie(snd lr)s args vs P Ii Rk Av(Cr P I)).
Qed.
Section ActR.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma chkR_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->
okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\okH H env' u /\okR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[chkR]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+ exact(decI_ok isW(fun _ _=>None)(fun _=>[])inS stat H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ exact(decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply YgK;exact(Yru x k K).
+ exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+ exact(YDD se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postR ie p lr),(ck(fun k=>keeps_local k p)ix),(postS ie p);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postR_ok H ie lr p s u Ii OR H0).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postS_sound ie p s u Ii H0).
+ exact(sok_SP se s u So(YEb(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(Yam4 ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(Yr1 s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(Yam4 ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yr1 s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(ckR(fun k=>keeps_local k p)lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(okR_same H _ s(dec_clock s)eq_refl(gaddR_ok H J _ s true g w(Mono s Ii)(okR_keep H lr _ s s OR(fun k _=>eq_refl))H0 Pw)).
+ exact(Ya5z g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ckR(fun k=>keeps_local k p)lr),(ck(fun k=>keeps_local k p)ix),J;
split;[cbn[chkR];rewrite(YaV8 _ 7 J Cl),!YaM1,ckR_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|apply(okR_keep H lr _ s u OR);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|refine(Ya5w _ _ u Cl(YakG[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yr1 _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okR_keep H lr _ s _ OR);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(Y6G se s _ key So);intros x N;rewrite YgK by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd |None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+ assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YbTl ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(Yauw s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-;lia.
+ assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)
by(intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(okR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>Yru key k K(eq_sym Q))))as(Om' & Rk').
destruct OR as(Om & Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
pose proof En as En0;destruct En0 as(vs & Av & _);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
* apply okRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as <-.
destruct(YarO ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv & -> & l0 & h0 & El & _ & Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>
destruct(Yauw s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(HA key sh _ q s At)Ev)as(pp & -> & Bd)end.
intros x L px[Eq|[]];injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-.
exists l0;split;[rewrite(YaWF s _ La(fun k I=>Kk k(fun Q=>Yb3E key La k M I(eq_sym Q))));exact El|lia].
* apply Ya8Q;[|exact Rk'].
refine(Yc7s ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w & pv & -> & Pv & B);exists w,pv;split;[apply Yni|split;assumption].
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
* lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w & -> & Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(YaWm key(lo,hi)ie _ w Ii' Bw).
* apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(YDD se _ key sh val So' Hs)end.
Qed.
Theorem chkR_sound se env lr ix ie q(u:state 64 F):chkR isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->okH H env e ->okR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\okH H env' u /\okR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' & env' & lr' & ix' & ie' & A' & O' & OR' & Oi' & Ii' & S');exact(chkR_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActR.
Lemma storeR_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->Yi5 de=None ->
okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O(Om & Rk)Oi Ii Og So D V;cbn[chkR]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Yaik se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(Yaxy isW(fun _ _=>None)(fun _=>[])inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YcpZ[]stat H env ie s de(8*n)dst Hd O Og Ii(Yr1 s)A D)].
- pose proof(pokR_sound env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);lia.
Qed.
Lemma byteR_site {F} H se env lr ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(StoreByte de dv)=true ->
okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros Hd A O(Om & Rk)Oi Ii Og D;cbn[chkR]in A;apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(Yaxy isW(fun _ _=>None)(fun _=>[])inS stat H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YcpZ[]stat H env ie s de 1 dst Hd O Og Ii(Yr1 s)A D)].
- pose proof(pokR_sound env(fst lr)ie(snd lr)H s de 1 dst Hd O Om Ii Rk A ltac:(lia)D);lia.
Qed.
Lemma YjAN {F}(x:state 64 F)f ts vs:(forall i,In i(map fst ts) ->FLOOKUP(locals x)(pname f i)=nth_error vs i) ->
lterm x(map(fun t=>(pname f(fst t),snd t))ts)=pvt vs ts.
Proof.
induction ts as[|[i a]r IH];intro K;[reflexivity|];cbn[map lterm pvt fst snd].
rewrite(K i(or_introl eq_refl)),IH by(intros j I;exact(K j(or_intror I)));reflexivity.
Qed.
Lemma YdDD {F}(x:state 64 F)f P vs:(forall i,In i(map fst(snd P)) ->FLOOKUP(locals x)(pname f i)=nth_error vs i) ->leval x(ptrans f P)=pval P vs.
Proof. intro K;unfold leval,ptrans,pval;cbn[fst snd];rewrite(YjAN x f _ vs K);reflexivity. Qed.
Lemma entry_okR {F} H(s:state 64 F)f args vs bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->fcheckR isW alts inS stat rets prel prr rrel f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
(forall jp,In jp(prel f) ->YQT H jp vs) ->(forall P,In P(prr f) ->Ybww P vs) ->
chkR isW alts inS stat rets prel prr rrel(params f)(env0(fun _=>fst al)f)(lr0 prel prr f)[] (ie0A al f)bd=true /\okH H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\iok(ie0A al f)(set_locals ls(dec_clock s)) /\okR H(lr0 prel prr f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C En Av Fc Sp Ip Pr Pq.
assert(LR:okR H(lr0 prel prr f)(set_locals ls(dec_clock s))).
{ unfold fcheckR in Fc;destruct En as(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
set(x0:=set_locals(FEMPTY |++ ZIP(MAP fst ps,vs))(dec_clock s)).
assert(PN:forall i,(i<length ps)%nat ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros i Li;unfold x0,pname,params;cbn[locals set_locals];rewrite D;destruct(nth_error ps i)as[[x sh]|]eqn:Ni;[|apply nth_error_None in Ni;lia].
apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Ni;reflexivity]. }
assert(PNx:forall P:plin,forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P)=true ->forall i,In i(map fst(snd P)) ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros P Fb i I;apply in_map_iff in I as([i' a] & <- & I);rewrite forallb_forall in Fb;pose proof(Fb _ I)as Li;apply Nat.ltb_lt in Li;exact(PN i' Li). }
apply andb_true_iff in Fc as(Fc & _);apply andb_true_iff in Fc as(Fp & Fq).
rewrite forallb_forall in Fp,Fq;split.
- intros x L px I Lx;unfold lr0 in I;cbn[fst]in I;apply in_map_iff in I as([j P] & Eq & I);injection Eq as <- <-;cbn[fst snd]in Lx|-*.
pose proof(Fp _ I)as Fj;cbn[fst snd]in Fj;apply andb_true_iff in Fj as(Lj & Ft);apply Nat.ltb_lt in Lj.
change(FLOOKUP(locals x0)(pname f j)=Some(ValWord px))in Lx;rewrite(PN j Lj)in Lx;destruct(Pr _ I px Lx)as(pv & Pv & B).
exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YdDD x0 f P vs(PNx P Ft));exact Pv.
- intros L I;unfold lr0 in I;cbn[snd]in I;apply in_map_iff in I as(P & <- & I).
destruct(Pq _ I)as(pv & Pv & B);exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YdDD x0 f P vs(PNx P(Fq _ I)));exact Pv. }
destruct En as(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C in L.
unfold fcheckR,ie0A,env0,pname,params in Fc,Sp,Ip|-*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
apply andb_true_iff in Fc as(_ & Fa).
rewrite forallb_forall in Fa;specialize(Fa al Ial).
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fa as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YNu _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply YaST;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split;[|split;[|exact LR]]].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(YaIC _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Yby3 ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(YaxX _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(YNu _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YNu _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(YaIC _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
End ProvR2.
Section GlobalR.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv)(lrs:lrE).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chkR isW alts inS stat rets prel prr rrel se0 en0 lrs[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okR H lrs start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckR isW alts inS stat rets prel prr rrel f=true.
Hypothesis HRall:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRRall:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Theorem actR_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->
exists se env lr ix ie,chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true /\okH H env u /\okR H lr u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chkR_sound isW alts inS stat rets prel prr rrel H rb start C Hd HS _ _ HRall HRRall se0 en0 lrs[] []q u Root Ro Rl(okIx_nil _)(Ybtf _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(YakS rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(YakS rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
pose proof(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie p f args Ap Here)as Cok.
pose proof En as En0;destruct En0 as(vs & Av & _).
pose proof(HGall p s(Yjv isW rb start _ _ _ _ A))as Og.
destruct(cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip Og Cok Av)as(Pr & Pq).
unfold cokR in Cok;rewrite Wf in Cok;apply andb_true_iff in Cok as(Cok & _);apply andb_true_iff in Cok as(Cok & _).
apply andb_true_iff in Cok as(Si & Ex);apply existsb_exists in Ex as(al & Ial & Alok);unfold altokR in Alok;apply andb_true_iff in Alok as(Rooms & Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Yaxy isW(fun _ _=>None)(fun _=>[])inS stat H env _ s _ r a Hd Op Oix Og P(YbFa ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iargR in P;cbn[fst snd]in P;rewrite N in P.
destruct(lbi ie(snd lr)x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(mmap_nth _ _ _ j x Av N)as(v & _ & Ev).
destruct(YcqW ie(snd lr)s x l h v Iip(proj2 ORp)Ae Ev)as(w & -> & Bw);exists w;split;[exact Ev|lia]. }
pose proof(YN _ _ C _ _(Yjv isW rb start _ _ _ _ A))as Cs.
destruct(entry_okR isW alts inS stat rets prel prr rrel H s f args vs bd ls rt al Ial Hd Cs En Av(Fall f Si)Bds Iarg Pr Pq)as(Ab & Ob & Sb & Ib & Rb).
refine(chkR_sound isW alts inS stat rets prel prr rrel H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ HRall HRRall _ _ _[]_ q u Ab Ob Rb(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(Yjv _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(Yjv _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem actR_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yi5 de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A K D V;destruct(actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(storeR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst v Hd Ap K Op ORp Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem actR_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
intros A D;destruct(actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(byteR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst Hd Ap Op ORp Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))D).
Qed.
 
Theorem actR_wcall b0 e0 q(s:state 64 F)f args vs:act isW rb start b0 e0 q s ->YJ q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->YQT H jp vs) /\(forall P,In P(prr f) ->Ybww P vs).
Proof.
intros A Here Av;destruct(actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip(HGall _ _(Yjv isW rb start _ _ _ _ A))(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie q f args Ap Here)Av).
Qed.


End GlobalR.
End QCj.

Module QIO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU QB1 QC1 LinDom LinRel QCj Qab QaC QDe QaY Qrr QdP QaP QED Qwi QCP.
Local Opaque Yi guestAst evaluate.
 
Fixpoint coeft(y:varname)(ts:list(varname*Z)):Z:=match ts with[]=>0%Z |(x,a)::r=>if bool_decide(x=y)then(a+coeft y r)%Z else coeft y r end.
Lemma YjAL {F}(s u:state 64 F)j wj wj' ts v:(forall k,In k(map fst ts) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->
FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->lterm s ts=Some v ->
lterm u ts=Some(v+coeft j ts*(Z.of_N(w2n wj')-Z.of_N(w2n wj)))%Z.
Proof.
intros K Ls Lu;revert v;induction ts as[|[x a]r IH];intros v E;cbn[lterm coeft]in *;[injection E as <-;f_equal;lia|].
destruct(lterm s r)as[t|]eqn:Er;[|destruct(FLOOKUP(locals s)x)as[[[?]| |]|];discriminate E].
rewrite(IH(fun k I N=>K k(or_intror I)N)t eq_refl).
destruct(bool_decide(x=j))eqn:Xj.
- apply bool_decide_spec in Xj;subst x;rewrite Ls in E;rewrite Lu;injection E as <-;cbn;f_equal;ring.
- assert(N:x<>j)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xj;discriminate Xj).
rewrite(K x(or_introl eq_refl)N);destruct(FLOOKUP(locals s)x)as[[[w]| |]|];try discriminate E;injection E as <-;f_equal;lia.
Qed.
Definition coefv(y:varname)(L:lin):Z:=coeft y(snd L).
Lemma YeE6 {F}(s u:state 64 F)j wj wj' L v:(forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->
FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->leval s L=Some v ->
leval u L=Some(v+coefv j L*(Z.of_N(w2n wj')-Z.of_N(w2n wj)))%Z.
Proof.
intros K Ls Lu E;unfold leval in *;destruct(lterm s(snd L))as[t|]eqn:T;[|discriminate E];injection E as <-.
rewrite(YjAL s u j wj wj' _ t K Ls Lu T);cbn;unfold coefv;f_equal;lia.
Qed.
 
Definition subpat(y:varname)(e:exp 64):option(word 64):=match e with Op asm.Sub[Var Local z;Const c]=>if bool_decide(z=y)then Some c else None |_=>None end.
Lemma Yhd8 y e c:subpat y e=Some c ->e=Op asm.Sub[Var Local y;Const c].
Proof.
unfold subpat;intro P;destruct e;try discriminate P.
all:repeat(match type of P with context[match ?zz with _=>_ end]=>lazymatch zz with bool_decide _=>fail |_=>destruct zz;try discriminate P end end).
all:destruct(bool_decide _)eqn:B in P;[|discriminate P];apply bool_decide_spec in B;subst;injection P as <-;reflexivity.
Qed.
Definition shiftL(y:varname)(c:Z)(L:lin):lin:=ladd L(lconst(coefv y L*c)).
Definition asgR(y:varname)(e:exp 64)(env:renv)(ie:ienv)(lr:lrE):lrE:=match subpat y e with
| Some c=>if ent ie(snd lr)(lsub(lconst(Z.of_N(w2n c)))(lx y))then
(map(fun p=>(fst p,shiftL y(Z.of_N(w2n c))(snd p)))(filter(fun p=>negb(bool_decide(fst p=y)))(fst lr)),map(shiftL y(Z.of_N(w2n c)))(snd lr))
else ckR(neqv y)lr
| None=>decR y e env ie lr end.
Lemma YdDE {F}(s:state 64 F)y(w c:word 64)(L:lin)(v:Z):FLOOKUP(locals s)y=Some(ValWord w) ->(Z.of_N(w2n c)<=Z.of_N(w2n w))%Z ->
leval s L=Some v ->leval(set_var y(ValWord(w-c)%w)s)(shiftL y(Z.of_N(w2n c))L)=Some v.
Proof.
intros Ly Le E;assert(Wc:w2n(w-c)%w=w2n w-w2n c)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;lia]).
pose proof(YeE6 s(set_var y(ValWord(w-c)%w)s)y w(w-c)%w L v(fun k _ N=>YgK s y _ k(fun Q=>N(eq_sym Q)))Ly(Yni s y _)E)as E'.
unfold shiftL;rewrite(Yaj3 _ _ _ _ _ E'(Y75 _ _));f_equal;rewrite Wc,N2Z.inj_sub by lia;ring.
Qed.
Lemma asgR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->okH H env s ->iok ie s ->okR H lr s ->eval s e=Some val ->
okR H(asgR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii OR E;unfold asgR;destruct(subpat y e)as[c|]eqn:Sp;[|exact(decR_ok H env ie lr s y e val Hd O Ii OR E)].
pose proof(Yhd8 y e c Sp)as ->.
destruct(ent ie(snd lr)_)eqn:En;[|exact(okR_keep H lr(neqv y)s _ OR(fun k K=>YgK s y val k(Yru y k K)))].
destruct(Ycca s _ _ _ E)as(w & c' & Ew & Ec & ->);cbn[eval]in Ew,Ec;injection Ec as <-.
destruct OR as(Om & Rk).
pose proof(YaAX ie(snd lr)s _ _ Ii Rk En(YV8 s _ _ _ _(Y75 s _)(Yagn s y w Ew)))as Le.
split.
- intros x L px I Lx;apply in_map_iff in I as([x0 L0] & Eq & I);injection Eq as <- <-;apply filter_In in I as(I & Nx);cbn[fst snd]in *.
apply negb_true_iff in Nx;assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Nx;discriminate Nx).
rewrite YgK in Lx by(intro Q;exact(Nxy(eq_sym Q))).
destruct(Om x0 L0 px I Lx)as(v & Ev & B);exists v;split;[exact(YdDE s y w c L0 v Ew ltac:(lia)Ev)|exact B].
- intros L I;apply in_map_iff in I as(L0 & <- & I);destruct(Rk L0 I)as(v & Ev & B).
exists v;split;[exact(YdDE s y w c L0 v Ew ltac:(lia)Ev)|exact B].
Qed.
Definition postL(env:renv)(ie:ienv)(p:prog 64)(lr:lrE):lrE:=match p with Assign Local y e=>asgR y e env ie lr |_=>postR ie p lr end.
Lemma postL_ok {F} H env ie lr p(s t:state 64 F):H<dimword 64 ->okH H env s ->iok ie s ->okR H lr s ->evaluate(p,s)=(None,t) ->okR H(postL env ie p lr)t.
Proof.
intros Hd O Ii OR E;destruct p;try exact(postR_ok H ie lr _ s t Ii OR E).
destruct v;[|exact(postR_ok H ie lr _ s t Ii OR E)].
destruct(YIl _ _ _ _ E)as(val & Ev & ->);exact(asgR_ok H env ie lr s _ _ val Hd O Ii OR Ev).
Qed.
 
Definition postSL(ie:ienv)(R:list lin)(p:prog 64):ienv:=match p with Assign Local y e=>iassignR ie R y e |_=>postS ie p end.
Lemma postSL_ok {F} ie R p(s t:state 64 F):iok ie s ->YYB R s ->evaluate(p,s)=(None,t) ->iok(postSL ie R p)t.
Proof.
intros Ii Rk E;destruct p;try exact(postS_sound ie _ s t Ii E).
destruct v;[|exact(postS_sound ie _ s t Ii E)].
destruct(YIl _ _ _ _ E)as(val & Ev & ->);exact(iassignR_ok s _ _ val ie R Ii Rk Ev).
Qed.
 
Definition Ycp0(j:varname)(a:prog 64):bool:=match a with
| Assign Local k(Op asm.Sub[Var Local k';Const o])=>bool_decide(k=j) && bool_decide(k'=j) &&(w2n o=?1) |_=>false end.
Lemma Yji6 j a:Ycp0 j a=true ->a=Ywp j.
Proof.
unfold Ycp0;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end).
repeat rewrite andb_true_iff in P;destruct P as((P1 & P2) & P3);apply bool_decide_spec in P1,P2;apply N.eqb_eq in P3;subst.
assert(Q:w=n2w 1)by(apply w2n_11;rewrite P3;reflexivity);subst w;reflexivity.
Qed.
Definition gpos(g:exp 64):option varname:=match g with Cmp asm.Lower(Const z)(Var Local j)=>if w2n z=?0 then Some j else None |_=>None end.
Lemma YiWz g j:gpos g=Some j ->g=positive_guard j.
Proof.
unfold gpos;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>lazymatch zz with N.eqb _ _=>fail |_=>destruct zz;try discriminate P end end).
match type of P with context[N.eqb(w2n ?z)0]=>destruct(N.eqb(w2n z)0)eqn:Z0;[|discriminate P];injection P as <-;apply N.eqb_eq in Z0;
assert(Q:z=n2w 0)by(apply w2n_11;rewrite Z0;reflexivity);subst z;reflexivity end.
Qed.
Definition cdpat(g:exp 64)(b:prog 64):option varname:=match gpos g,b with
| Some j,Seq a c=>if(Ycp0 j a && framed j c) ||(Ycp0 j c && framed j a)then Some j else None |_,_=>None end.
Lemma cd_step {F} g b j(s u:state 64 F)w r:cdpat g b=Some j ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(b,dec_clock s)=(r,u) ->
(r=None \/r=Some panSem.Continue) ->exists wj wj',FLOOKUP(locals s)j=Some(ValWord wj) /\FLOOKUP(locals u)j=Some(ValWord wj') /\w2n wj'<=w2n wj.
Proof.
intros P G Nz Ev Nr;unfold cdpat in P;destruct(gpos g)as[j0|]eqn:Gp;[|discriminate P].
assert(Hb:exists a c,b=Seq a c)by(destruct b;try discriminate P;eauto);destruct Hb as(a & c & ->).
destruct((Ycp0 j0 a && framed j0 c) ||(Ycp0 j0 c && framed j0 a))eqn:B;[|discriminate P];injection P as <-.
pose proof(YiWz g j0 Gp)as ->.
destruct(YeR7 j0 s w G Nz)as(wj & Lj & Pos).
assert(Res:resumes r)by(destruct Nr as[-> | ->];exact Logic.I).
exists wj;apply orb_true_iff in B as[B|B];apply andb_true_iff in B as(D & Fr);pose proof(Yji6 j0 _ D)as ->.
- pose proof(Ydq6 j0 c(dec_clock s)u wj r Lj Fr Ev Res)as Hw;unfold Ya in Hw.
exists(wj-n2w 1)%w;split;[exact Lj|split;[exact Hw|]];rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n wj);lia].
- destruct(YIP _ _ _ _ _ Ev)as[(r' & -> & Ea)|(m & Ea & Eb)].
+ exists wj;split;[exact Lj|split;[|lia]];rewrite(Ybl j0 a Fr _ _ _ Ea Res);exact Lj.
+ pose proof(Ybl j0 a Fr _ _ _ Ea Logic.I)as Km.
unfold Ywp in Eb;destruct r as[r0|].
* exfalso;destruct Nr as[Q|Q];[discriminate Q|injection Q as ->].
rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;destruct(eval m _);[destruct(is_valid_value _ _ _ _)|];discriminate Eb.
* destruct(YIl _ _ _ _ Eb)as(val & Ev2 & ->).
cbn[eval extra.OPT_MMAP]in Ev2;rewrite Km in Ev2;change(FLOOKUP(locals(dec_clock s))j0)with(FLOOKUP(locals s)j0)in Ev2;rewrite Lj in Ev2;cbn in Ev2;injection Ev2 as <-.
exists(wj-n2w 1)%w;split;[exact Lj|split;[apply Yni|]];rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n wj);lia].
Qed.
Definition cdkeep(j:varname)(b:prog 64)(lr:lrE):lrE:=
let K:=fun k=>keeps_local k b in let KJ:=fun k=>K k || bool_decide(k=j)in
(filter(fun e=>K(fst e) && lkeep KJ(snd e) &&(0<=?coefv j(snd e))%Z)(fst lr),filter(fun L=>lkeep KJ L &&(0<=?coefv j L)%Z)(snd lr)).
Lemma YhXX j b lr:cdkeep j b(cdkeep j b lr)=cdkeep j b lr.
Proof. unfold cdkeep;cbn[fst snd];rewrite !filter_idem;reflexivity. Qed.
Lemma YfBc {F} H j b lr(s u:state 64 F)wj wj':okR H lr s ->(forall k,keeps_local k b=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->
FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->w2n wj'<=w2n wj ->okR H(cdkeep j b lr)u.
Proof.
intros(Om & Rk)K Ls Lu Le.
assert(T:forall L v,lkeep(fun k=>keeps_local k b || bool_decide(k=j))L=true ->(0<=?coefv j L)%Z=true ->leval s L=Some v ->
exists v',leval u L=Some v' /\(v'<=v)%Z).
{ intros L v Kp Cn Ev;apply Z.leb_le in Cn.
assert(Kk:forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k I N;unfold lkeep in Kp;rewrite forallb_forall in Kp;pose proof(Kp k I)as P;apply orb_true_iff in P as[P|P];
[exact(K k P)|apply bool_decide_spec in P;contradiction]. }
rewrite(YeE6 s u j wj wj' L v Kk Ls Lu Ev);eexists;split;[reflexivity|nia]. }
split.
- intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & P);repeat rewrite andb_true_iff in P;destruct P as((Px & PL) & Pc).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v & Ev & B);destruct(T L v PL Pc Ev)as(v' & Ev' & B');exists v';split;[exact Ev'|lia].
- intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & P);apply andb_true_iff in P as(PL & Pc).
destruct(Rk L I)as(v & Ev & B);destruct(T L v PL Pc Ev)as(v' & Ev' & B');exists v';split;[exact Ev'|lia].
Qed.
Definition lkeepW(g:exp 64)(b:prog 64)(lr:lrE):lrE:=match cdpat g b with Some j=>cdkeep j b lr |None=>ckR(fun k=>keeps_local k b)lr end.
Lemma lkeepW_idem g b lr:lkeepW g b(lkeepW g b lr)=lkeepW g b lr.
Proof. unfold lkeepW;destruct(cdpat g b);[apply YhXX|apply ckR_idem]. Qed.
Lemma lkeepW_same {F} H g b lr(s:state 64 F):okR H lr s ->okR H(lkeepW g b lr)s.
Proof.
intro OR;unfold lkeepW;destruct(cdpat g b)as[j|];[|exact(okR_keep H lr _ s s OR(fun k _=>eq_refl))].
destruct(FLOOKUP(locals s)j)as[[[wj]| |]|]eqn:Lj.
- exact(YfBc H j b lr s s wj wj OR(fun k _=>eq_refl)Lj Lj(N.le_refl _)).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
Qed.
Section ProvL.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Fixpoint chkL(se:senv)(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkL se env lr ix ie a &&(exitsS ie a ||
chkL se(ck(fun k=>keeps_local k a)env)(postL env ie a lr)(ck(fun k=>keeps_local k a)ix)(postSL ie(snd lr)a)b)
| If g a b=>match gdec ie g with Some true=>chkL se env(gaddR true ie g lr)ix(refT[]g ie)a |Some false=>chkL se env(gaddR false ie g lr)ix(refFS g ie)b
|None=>chkL se env(gaddR true ie g lr)ix(refT[]g ie)a && chkL se env(gaddR false ie g lr)ix(refFS g ie)b end
| While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with
| Some J=>chkL se(ck(fun k=>keeps_local k b)env)(gaddR true J g(lkeepW g b lr))(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b |None=>false end
| Dec y sh e b=>chkL((y,sh)::se)(decI stat y e env ie)(decR y e env ie lr)(ck(neqv y)ix)(iassignR ie(snd lr)y e)b
| DecCall y sh f args b=>cokR isW alts inS stat prel prr env lr ix ie f args && chkL((y,sh)::se)(cbdcA y f args env ie)(cbdcR rrel y f args env ie lr)(ck(neqv y)ix)
(match rets f args ie with Some bd=>iset ie y bd |None=>ikill y ie end)b
| panLang.Call o f args=>cokR isW alts inS stat prel prr env lr ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkL(srem key se)(ck(neqv key)env)(ckR(neqv key)lr)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match Yi5 de with Some _=>true |None=>match vsz se dv with Some n=>pokA stat env ix ie de(8*n) || pokR env(fst lr)ie(snd lr)de(Z.of_N(8*n)) |None=>false end end
| StoreByte de _=>pokA stat env ix ie de 1 || pokR env(fst lr)ie(snd lr)de 1
| _=>true end.
End ProvL.
Section ProvL2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Section ActL.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
scratchStart<=H /\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma chkL_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->
okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\okH H env' u /\okR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(YcV b e p s C At)as Cs.
destruct L;cbn[chkL]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+ exact(decI_ok isW(fun _ _=>None)(fun _=>[])inS stat H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ exact(decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply YgK;exact(Yru x k K).
+ exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+ exact(YDD se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postL env ie p lr),(ck(fun k=>keeps_local k p)ix),(postSL ie(snd lr)p);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postL_ok H env ie lr p s u Hd O Ii OR H0).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postSL_ok ie(snd lr)p s u Ii(proj2 OR)H0).
+ exact(sok_SP se s u So(YEb(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(Yam4 ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(Yr1 s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(Yam4 ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(Yr1 s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(lkeepW g p lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(okR_same H _ s(dec_clock s)eq_refl(gaddR_ok H J _ s true g w(Mono s Ii)(lkeepW_same H g p lr s OR)H0 Pw)).
+ exact(Ya5z g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Yac7(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(lkeepW g p lr),(ck(fun k=>keeps_local k p)ix),J;
split;[cbn[chkL];rewrite(YaV8 _ 7 J Cl),!YaM1,lkeepW_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(okH_keep H env _ s u O);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|unfold lkeepW;destruct(cdpat g p)as[j|]eqn:Cp;
[destruct(cd_step g p j s u w r Cp G Nz Ev Hr)as(wj & wj' & Lj & Lj' & Le);
exact(YfBc H j p lr s u wj wj' OR(fun k K=>YeV k(p,dec_clock s)K r u Ev NE)Lj Lj' Le)
|apply(okR_keep H lr _ s u OR);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)]
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeV k(p,dec_clock s)K r u Ev NE)
|refine(Ya5w _ _ u Cl(YakG[](p,dec_clock s)(refT[]g J)r u eq_refl _(Yr1 _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(Yr1 s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okR_keep H lr _ s _ OR);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(Y6G se s _ key So);intros x N;rewrite YgK by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd |None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+ assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite YgK by exact(Yru key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YbTl ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(Yauw s u _ body ls rt w val Cs En Ar'(proj2(HA key sh _ q s At))Ev)as(pp & -> & Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-;lia.
+ assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)
by(intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(okR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>Yru key k K(eq_sym Q))))as(Om' & Rk').
destruct OR as(Om & Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
pose proof En as En0;destruct En0 as(vs & Av & _);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
* apply okRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as <-.
destruct(YarO ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv & -> & l0 & h0 & El & _ & Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>
destruct(Yauw s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(proj2(HA key sh _ q s At))Ev)as(pp & -> & Bd)end.
intros x L px[Eq|[]];injection Eq as <- <-;rewrite Yni;intro Q;injection Q as <-.
exists l0;split;[rewrite(YaWF s _ La(fun k I=>Kk k(fun Q=>Yb3E key La k M I(eq_sym Q))));exact El|lia].
* apply Ya8Q;[|exact Rk'].
refine(Yc7s ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w & pv & -> & Pv & B);exists w,pv;split;[apply Yni|split;assumption].
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite YgK by exact(Yru key k K);reflexivity.
+ destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
* lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w & -> & Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(YaWm key(lo,hi)ie _ w Ii' Bw).
* apply(Y1g key ie s _ Ii);intros k Nk;rewrite YgK by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(YDD se _ key sh val So' Hs)end.
Qed.
Theorem chkL_sound se env lr ix ie q(u:state 64 F):chkL isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->okH H env e ->okR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\okH H env' u /\okR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' & env' & lr' & ix' & ie' & A' & O' & OR' & Oi' & Ii' & S');exact(chkL_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActL.
Lemma storeL_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->Yi5 de=None ->
okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->okG H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O(Om & Rk)Oi Ii Og So D V;cbn[chkL]in A;rewrite K in A;destruct(vsz se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydeg se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(Yaxy isW(fun _ _=>None)(fun _=>[])inS stat H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YcpZ[]stat H env ie s de(8*n)dst Hd O Og Ii(Yr1 s)A D)].
- pose proof(pokR_sound env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);lia.
Qed.
End ProvL2.
End QIO.

Module QIG.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcr Qh7 Qbw QJ Qac QbU Qa3 Ql1 SiteEm QN QT.

Open Scope N_scope.

Definition YVz:=Yh guestFn_bn_divmnu.

Local Example bn_division_sites_checked:
(forallb(fun f=>memb f dvC)(callees YVz)=true) /\
(forallb(fun p=>match p with StoreByte _ _=>false |_=>true end)(subs YVz)=true) /\
YoO YVz=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi evaluate.

Definition Yed1 {F}(en:state 64 F)(H:N):Prop:=
forall de dv s dst v,
lreach YVz en(panLang.Store de dv)s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.

Theorem YhMY {F}(en t:state 64 F)a r:
code en=Yi ->Yed1 en(w2n a) ->
evaluate(YVz,en)=(r,t) ->memory t a=memory en a.
Proof.
intros Code Bound Run.
destruct bn_division_sites_checked as(Root & NoBytes & Checked).
destruct dvC_ok as(_ & Closed & Stores).
assert(Scope:forall p(s:state 64 F),reached YVz en p s ->
lreach YVz en p s \/exists g,In g dvC /\In p(subs(bodyof g))).
{ intros p s R;exact(YaDn YVz en dvC Code
(fun f I=>YqT f dvC(proj1(forallb_forall _ _)Root f I))
(fun g f Ig I=>YqT f dvC(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)Closed g Ig)f I))p s R). }
assert(Layout:YeI YVz en a).
{ split.
- intros de dv s dst v R D V.
destruct(Scope _ _ R)as[L|(g & G & I)].
+ apply YWe;exact(Bound _ _ _ _ _ L D V).
+ exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N.
- intros de dv s dst R D;exfalso.
destruct(Scope _ _ R)as[L|(g & G & I)].
+ pose proof(proj1(forallb_forall _ _)NoBytes _(lreach_sub _ _ _ _ L))as N;discriminate N.
+ pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N. }
exact(YgH YVz en a Code Layout(YVz,en)
(reached_root _ _)Checked r t Run).
Qed.
End QIG.

Module QI3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qh7 Qr5 QzU QB1 QC1 LinDom LinRel QCj Qab QaC QDe QaY Qrr QdP QaP QED Qwi QCP.
Import QIO Qcr QIG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
 
Definition dvL(f:funname):list(nat*plin):=[].
Definition dvP(f:funname):list plin:=[].
Definition dvRR(f:funname):list(plin*Z):=[].
Definition dvA(f:funname):list(list(nat*N)*list(nat*(N*N))):=[].
Definition dvRets(f:funname)(args:list(exp 64))(ie:ienv):option(N*N):=None.
Definition vq:=strlit "q". Definition vr:=strlit "r". Definition vm:=strlit "m". Definition vn':=strlit "n".
Definition vun:=strlit "un". Definition vvn:=strlit "vn".
Definition dv_lr:lrE:=([(vq,(0%Z,[(vm,8%Z)]));(vr,(0%Z,[(vn',8%Z)]));(vun,(8%Z,[(vm,8%Z)]));(vvn,(0%Z,[(vn',8%Z)]))],
[(0%Z,[(vn',1%Z);(vm,(-1)%Z)]);(1%Z,[(vn',(-1)%Z)])]).
Definition dv_ie:ienv:=[(vm,(0,4096));(vn',(1,4096))].
Definition dv_chk:=chkL(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR[] []dv_lr[]dv_ie YVz.
Definition YepY(p:prog 64):bool:=match p with DecCall _ _ f _ _=>negb(bool_decide(f=strlit "alloc")) |_=>true end.
Definition YepZ(p:prog 64):bool:=match p with panLang.Store de _=>match Yi5 de with None=>true |Some _=>false end |_=>true end.
Example dv_ok:dv_chk=true /\forallb YepY(subs YVz)=true /\forallb YepZ(subs YVz)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
End QI3.

Module QJr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import QIO QI3 LinRel QCj.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa QdO.
Import Qkt QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE.
Import QdS QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab.
Import Qhw QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe.
Import Qmw QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq.
Import QsI RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH.
Import QsP QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC.
Import Qj5 QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5.
Import Qpy Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL.
Import Qrr Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql.
Import Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX.
Import QaB QdP Qq9 Qln Qw6 Qw9 QmX QCY Qh7 QAN Qr5 QzU.
Import QB1 QC1 LinDom QaC QDe QaY QaP QED Qwi QCP Qcr QIG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Section ProvLlo.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Fixpoint chkLlo(se:senv)(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>chkLlo se env lr ix ie a &&(exitsS ie a ||
chkLlo se(ck(fun k=>keeps_local k a)env)(postL env ie a lr)(ck(fun k=>keeps_local k a)ix)(postSL ie(snd lr)a)b)
| If g a b=>match gdec ie g with Some true=>chkLlo se env(gaddR true ie g lr)ix(refT[]g ie)a |Some false=>chkLlo se env(gaddR false ie g lr)ix(refFS g ie)b
|None=>chkLlo se env(gaddR true ie g lr)ix(refT[]g ie)a && chkLlo se env(gaddR false ie g lr)ix(refFS g ie)b end
| While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with
| Some J=>chkLlo se(ck(fun k=>keeps_local k b)env)(gaddR true J g(lkeepW g b lr))(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b |None=>false end
| Dec y sh e b=>chkLlo((y,sh)::se)(decI stat y e env ie)(decR y e env ie lr)(ck(neqv y)ix)(iassignR ie(snd lr)y e)b
| DecCall y sh f args b=>cokR isW alts inS stat prel prr env lr ix ie f args && chkLlo((y,sh)::se)(cbdcA y f args env ie)(cbdcR rrel y f args env ie lr)(ck(neqv y)ix)
(match rets f args ie with Some bd=>iset ie y bd |None=>ikill y ie end)b
| panLang.Call o f args=>cokR isW alts inS stat prel prr env lr ix ie f args && match o with Some(_,Some(_,(key,h)))=>chkLlo(srem key se)(ck(neqv key)env)(ckR(neqv key)lr)(ck(neqv key)ix)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match Yi5 de with Some _=>true |None=>match vsz se dv with Some n=>pokR env(fst lr)ie(snd lr)de(Z.of_N(8*n)) |None=>false end end
| StoreByte de _=>pokR env(fst lr)ie(snd lr)de 1
| _=>true end.
End ProvLlo.
Section ProvL2lo.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Section ActL.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
scratchStart<=H /\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.




End ActL.
End ProvL2lo.









 
End QJr.

Module QEg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qct Qae QJr QI3.
Import Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom QDe.
Import QED QIG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 




Definition kmem(K:list varname)(x:varname):bool:=existsb(fun k=>bool_decide(k=x))K.
Definition krm(y:varname)(K:list varname):=List.filter(fun k=>negb(bool_decide(k=y)))K.
Definition kkeep(p:prog 64)(K:list varname):=List.filter(fun k=>keeps_local k p)K.
Definition wexp(e:exp 64):bool:=match e with Op _ _|Panop _ _|panLang.Const _=>true |_=>false end.
Definition lreq(f:funname):list nat:=if bool_decide(f=strlit "bn_mod")then[4;5;6;7]%nat else if bool_decide(f=strlit "bn_divmnu")then[0;1;6;7]%nat else[].
Definition argsK(K:list varname)(args:list(exp 64))(ix:list nat):bool:=
forallb(fun i=>match nth_error args i with Some(Var Local x)=>kmem K x |_=>false end)ix.
Definition alloc_ok(y:varname)(args:list(exp 64)):bool:=negb(bool_decide(y=strlit "out")) && match args with[e]=>wexp e |_=>false end.
Fixpoint lbk(K:list varname)(p:prog 64):bool:=match p with
| Seq a b=>lbk K a && lbk(kkeep a K)b
| If _ a b=>lbk K a && lbk K b
| While _ b=>lbk(kkeep b K)b
| Dec y _ _ b=>lbk(krm y K)b
| DecCall y _ f args b=>argsK K args(lreq f) &&
(if bool_decide(f=strlit "alloc")then alloc_ok y args && lbk(y::krm y K)b else lbk(krm y K)b)
| panLang.Call o f args=>argsK K args(lreq f) && match o with Some(_,Some(_,(key,h)))=>lbk(krm key K)h |_=>true end
| _=>true end.








Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.




Section LBK.
Context {F:Type}(low:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->alloc_ok y args=true ->
exists hp,Yo s hp /\low<=w2n hp.




End LBK.


Lemma mmap_nth {F}(s:state 64 F)l vs i a:extra.OPT_MMAP(eval s)l=Some vs ->nth_error l i=Some a ->exists b,eval s a=Some b /\nth_error vs i=Some b.
Proof.
revert vs i;induction l as[|x l IH];intros vs i M N;[destruct i;discriminate N|].
cbn[extra.OPT_MMAP]in M;destruct(eval s x)as[bx|]eqn:Ex;[|discriminate M].
destruct(extra.OPT_MMAP(eval s)l)as[vl|]eqn:Ml;[|discriminate M];injection M as <-.
destruct i as[|i];cbn in N|-*;[injection N as <-;exists bx;auto|exact(IH vl i eq_refl N)].
Qed.


















Lemma YiBM {F}(p:prog 64)(s:state 64 F)f args body ls rt:YJ p f args ->QJ.entry_call s f args body ls rt ->
child_run p s body(set_locals ls(dec_clock s)).
Proof. intros H En;destruct p;cbn[YJ]in H;try contradiction;destruct H as[-> ->];first[exact(called_run _ _ _ _ _ _ _ En)|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. Qed.
 
End QEg.

Module QJG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Definition bn_contract {F}(e3:state 64 F):=exists H q r m n un vn,H<dimword 64 /\
FLOOKUP(locals e3)vq=Some(ValWord q) /\FLOOKUP(locals e3)vr=Some(ValWord r) /\FLOOKUP(locals e3)vm=Some(ValWord m) /\
FLOOKUP(locals e3)vn'=Some(ValWord n) /\FLOOKUP(locals e3)vun=Some(ValWord un) /\FLOOKUP(locals e3)vvn=Some(ValWord vn) /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
w2n q+8*w2n m<=H /\w2n r+8*w2n n<=H /\w2n un+8*w2n m+8<=H /\w2n vn+8*w2n n<=H.
End QJG.

Module Qua.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qyq.
 
Definition hashW:=map strlit["sha256";"ripemd160"].
Definition isW3 f:=isW1 f || memb f hashW.
Definition wreq3(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "sha256")then match args with[_;_;d]=>Some[(d,32)] |_=>None end
else if bool_decide(f=strlit "ripemd160")then match args with[_;_;d]=>Some[(d,20)] |_=>None end
else wreq1 f args.
Fixpoint reach3(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with[]=>seen
| f::rest=>if memb f seen then reach3 n seen rest else if isW3 f then reach3 n seen rest else reach3 n(f::seen)(callees(bodyof f)++rest)end end.
Definition rootS3 r:=filter(fun f=>negb(isW3 f))(reach3 5000[] [r]).
 
Section Inf3.
Variable sp:funname->list(nat*N).
Definition callreq3 al ix f args:=if isW3 f then match wreq3 f args with Some rs=>flat_map(fun r=>onei al ix(fst r)(snd r))rs |None=>[]end
else flat_map(fun jr=>match nth_error args(fst jr)with Some e=>onei al ix e(snd jr) |None=>[]end)(sp f).
Fixpoint ireq3 al ix(se:senv)(p:prog 64):list(varname*N):=match p with
| Seq a b|If _ a b=>ireq3 al ix se a++ireq3 al ix se b
| While g b=>ireq3 al(ixadd g ix)se b
| Dec y sh e b=>ireq3((y,resolve al e)::al)ix((y,sh)::se)b
| DecCall y sh f args b=>callreq3 al ix f args++ireq3((y,None)::al)ix((y,sh)::se)b
| panLang.Call o f args=>callreq3 al ix f args++match o with Some(_,Some(_,(key,h)))=>ireq3((key,None)::al)ix se h |_=>[]end
| panLang.Store de dv=>match Yi5 de with Some _=>[] |None=>match vsize se dv with Some n=>onei al ix de(8*n) |None=>[]end end
| StoreByte de _=>onei al ix de 1
| _=>[]end.
End Inf3.
Definition Ylgt(sp:funname->list(nat*N))(f:funname):list(nat*N):=
let ps:=params f in let rs:=ireq3 sp(map(fun p=>(fst p,Some(fst p,0)))ps)[]ps(bodyof f)in
filter(fun jr=>negb(N.eqb(snd jr)0))(map(fun jp=>(fst jp,maxreq rs(fst(snd jp))))(idx ps 0)).
Fixpoint iter3(n:nat)(fs:list funname)(t:list(funname*list(nat*N))):list(funname*list(nat*N)):=match n with O=>t |S n=>iter3 n fs(map(fun f=>(f,Ylgt(tlook t)f))fs)end.
Definition closed3:=map strlit["pre_sha256";"pre_kzg_point_evaluation";"pre_ripemd160"].
Definition allS3:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootS3 r))closed3[].
Definition T3:=iter3 30 allS3[].
Definition spT3:=tlook T3.
Definition rootok3(r:funname):bool:=
let calleesHere:=rootS3 r in
chk isW3 wreq3 spT3(fun g=>memb g calleesHere)statT[] [] [] (bodyof r) &&
forallb(fcheck isW3 wreq3 spT3(fun g=>memb g calleesHere)statT)calleesHere && root_keeps(bodyof r).
Example closed3_ok:forallb rootok3 closed3=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed3.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed3.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
 
Hypothesis Start:okG H statT start.
Lemma Yefb:rootok3 r=true.
Proof. pose proof closed3_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma YbDq f:memb f(rootS3 r)=true ->fcheck isW3 wreq3 spT3(fun g=>memb g(rootS3 r))statT f=true.
Proof. intro M;pose proof Yefb as A;apply andb_true_iff in A as(A & _);apply andb_true_iff in A as(_ & A);rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
Lemma c3_chk:chk isW3 wreq3 spT3(fun g=>memb g(rootS3 r))statT[] [] [] (bodyof r)=true.
Proof. pose proof Yefb as A;apply andb_true_iff in A as(A & _);apply andb_true_iff in A;tauto. Qed.
Lemma Yefa:root_keeps(bodyof r)=true.
Proof. pose proof Yefb as A;apply andb_true_iff in A;tauto. Qed.
Lemma c3_HG q(u:state 64 F):reached(bodyof r)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof r)start C Yefa Start q u). Qed.
Lemma okH3:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok3:sok[]start.
Proof. intros x sh G;discriminate G. Qed.


Theorem Ycir b0 e0 de dv(s:state 64 F)dst:act isW3(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(YbTm isW3 wreq3 spT3 _ statT H(bodyof r)start[] []C Hd HS HAall c3_chk c3_HG okH3 sok3 YbDq b0 e0 de dv s dst). Qed.
Theorem YbEg b0 e0 q(s:state 64 F)f args:act isW3(bodyof r)start b0 e0 q s ->YJ q f args ->isW3 f=true ->
exists rs,wreq3 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(YcGF isW3 wreq3 spT3 _ statT H(bodyof r)start[] []C Hd HS HAall c3_chk c3_HG okH3 sok3 YbDq b0 e0 q s f args). Qed.


End Closed3.
End Qua.

Module QDm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qua Qr5 QzU QB1 QC1 Qfk Qx7.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition isWM f:=isW3 f || bool_decide(f=strlit "modexp").


Definition retsM(f:funname)(args:list(exp 64))(ie:ienv):option(N*N):=if bool_decide(f=strlit "min")then match args with
| [x;y]=>match aev ie[]x,aev ie[]y with Some(lx,hx),Some(ly,hy)=>Some(N.min lx ly,N.min hx hy) |_,_=>None end |_=>None end else None.
Fixpoint reachM(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with[]=>seen
| f::rest=>if memb f seen then reachM n seen rest else if isWM f then reachM n seen rest else reachM n(f::seen)(callees(bodyof f)++rest)end end.
Definition mR:=strlit "pre_modexp".
Definition mS:=filter(fun f=>negb(isWM f))(reachM 5000[] [mR]).
Definition mT:=iter3 30 mS[].
Definition malts(f:funname):list(list(nat*N)*list(nat*(N*N))):=[(tlook mT f,[])].


Strategy opaque[mS mT malts].
Example min_decl:FLOOKUP Yi(strlit "min")=Some([(strlit "a",One);(strlit "b",One)],
(Seq(If(Cmp asm.Lower(Var Local(strlit "a"))(Var Local(strlit "b")))(panLang.Return(Var Local(strlit "a")))panLang.Skip)(panLang.Return(Var Local(strlit "b"))),One)).
Proof. vm_compute;reflexivity. Qed.
 
Lemma YjH3 {F}(s:state 64 F)f args body ls rt val u ie lo hi:code s=Yi ->iok ie s ->retsM f args ie=Some(lo,hi) ->
QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Proof.
intros C Ii R En Ev;unfold retsM in R;destruct(bool_decide(f=strlit "min"))eqn:Fm;[|discriminate R];apply bool_decide_spec in Fm;subst f.
destruct args as[|x[|y[|z rest]]];try discriminate R.
destruct(aev ie[]x)as[[lx hx]|]eqn:Ax;[|discriminate R];destruct(aev ie[]y)as[[ly hy]|]eqn:Ay;[|discriminate R];injection R as <- <-.
destruct En as(vs & Args & L & Cl);cbn[extra.OPT_MMAP]in Args.
destruct(eval s x)as[vx|]eqn:Ex;[|discriminate Args];destruct(eval s y)as[vy|]eqn:Ey;[|discriminate Args];injection Args as <-.
destruct(Y7c ie[]s Ii(Yr1 s)x lx hx vx Ax Ex)as(wx & -> & Bx).
destruct(Y7c ie[]s Ii(Yr1 s)y ly hy vy Ay Ey)as(wy & -> & By).
rewrite C in L;destruct(Y8x _ _ _ _ min_decl _ _ _ _ L)as(-> & ->).
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in Ev end.
assert(La:FLOOKUP(locals en)(strlit "a")=Some(ValWord wx))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lb:FLOOKUP(locals en)(strlit "b")=Some(ValWord wy))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev;rewrite ?fix_clock_evaluate in Ev.
destruct(evaluate(If(Cmp asm.Lower(Var Local(strlit "a"))(Var Local(strlit "b")))(panLang.Return(Var Local(strlit "a")))panLang.Skip,en))as[[r|]m]eqn:Ei.
- injection Ev as -> _.
rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wx wy)eqn:Lo;cbn in Ei.
+ destruct(Yly en m(Var Local(strlit "a"))wx val La Ei)as(-> & _).
apply WORD_LO in Lo;exists wx;split;[reflexivity|lia].
+ rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;discriminate Ei.
- rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wx wy)eqn:Lo;cbn in Ei.
+ exfalso;rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La in Ei;destruct(_<=?_)in Ei;discriminate Ei.
+ rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;injection Ei as <-.
destruct(Yly en u(Var Local(strlit "b"))wy val Lb Ev)as(-> & _).
assert(N:w2n wy<=w2n wx)by(apply N.nlt_ge;intro Q;rewrite(proj2(WORD_LO wx wy)Q)in Lo;discriminate Lo).
exists wy;split;[reflexivity|lia].
Qed.
Section Closed6.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
















End Closed6.
End QDm.

Module QDn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QbU Qq9 Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN Qpj Qr5 QdP QHh Qa3 Qcr QyN Qln.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma while_step {F} g b(s t:state 64 F)r:evaluate(While g b,s)=(r,t) ->
(exists w,eval s g=Some(ValWord w) /\w=n2w 0 /\r=None /\t=s) \/
(exists w,eval s g=Some(ValWord w) /\w<>n2w 0 /\clock s<>0 /\exists r1 u1,evaluate(b,dec_clock s)=(r1,u1) /\
(((r1=None \/r1=Some Continue) /\evaluate(While g b,u1)=(r,t)) \/(r1=Some Break /\r=None /\t=u1) \/
(r1<>None /\r1<>Some Continue /\r1<>Some Break /\r=r1 /\t=u1))) \/
(r<>None /\forall v,r<>Some(Return v)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try(right;right;injection E as <- <-;split;[discriminate|intros v D;discriminate D]).
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
2:{ left;apply negb_false_iff,bool_decide_spec in Z;injection E as <- <-;exists w;auto. }
apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
destruct(clock s=?0)eqn:C;[right;right;injection E as <- <-;split;[discriminate|intros v D;discriminate D]|apply N.eqb_neq in C].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(b,dec_clock s))as[r1 u1]eqn:B.
right;left;exists w;split;[reflexivity|split;[exact Nz|split;[exact C|exists r1,u1;split;[reflexivity|]]]].
destruct r1 as[[| | | |v|tag exn|ev']|];
try(right;right;injection E as <- <-;repeat split;discriminate);
[right;left;injection E as <- <-;auto|left;split;[right;reflexivity|exact E]|left;split;[left;reflexivity|exact E]].
Qed.
Definition Yclx:exp 64:=Op asm.Add[Var Local(strlit "p");Panop Mul[Op asm.Sub[Var Local(strlit "n");Const(n2w 1)];Const(n2w 8)]].
Definition dl_g:exp 64:=Cmp asm.Lower(Const(n2w 0))(Var Local(strlit "n")).
Definition dl_B:prog 64:=Seq(If(Cmp asm.NotEqual(panLang.Load One Yclx)(Const(n2w 0)))(panLang.Return(Var Local(strlit "n")))panLang.Skip)
(Assign Local(strlit "n")(Op asm.Sub[Var Local(strlit "n");Const(n2w 1)])).
Example dl_shape:Yh guestFn_digits_len=Seq(While dl_g dl_B)(panLang.Return(Const(n2w 0))).
Proof. reflexivity. Qed.
Lemma return_var {F}(x y:state 64 F)k v r:FLOOKUP(locals x)k=Some v ->evaluate(panLang.Return(Var Local k),x)=(r,y) ->r=Some(Return v) \/r=Some Error.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite L in E.
repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);injection E as <- _;auto.
Qed.
Lemma YbfV {F} g a b(x y:state 64 F)r:evaluate(If g a b,x)=(r,y) ->
(exists w,eval x g=Some(ValWord w) /\evaluate((if negb(bool_decide(w=n2w 0))then a else b),x)=(r,y)) \/(r=Some Error /\y=x).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x g)as[[[w]| |]|]eqn:G;try(right;injection E as <- <-;auto;fail);left;exists w;split;[reflexivity|destruct(negb _);exact E].
Qed.
Lemma cmp_eq {F}(x:state 64 F)c a b:eval x(Cmp c a b)=match eval x a,eval x b with
| Some(Val(Word wa)),Some(Val(Word wb))=>Some(ValWord(if asm.word_cmp c wa wb then n2w 1 else n2w 0)) |_,_=>None end.
Proof. reflexivity. Qed.
Lemma Yldm {F}(x y:state 64 F)r:evaluate(panLang.Skip,x)=(r,y) ->r=None /\y=x.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];intro E;injection E as <- <-;auto. Qed.
Lemma YhdZ(k:N):1<=k ->k<dimword 64 ->((n2w k:word 64)-n2w 1)%w=n2w(k-1).
Proof.
intros H1 Hk;apply w2n_11;rewrite word_sub_w2n;[rewrite !w2n_n2w,!N.mod_small;lia|apply WORD_LS;rewrite !w2n_n2w,!N.mod_small;lia].
Qed.
Lemma YfRJ {F}:forall k(s t:state 64 F)r w0 pv,w2n w0=N.of_nat k ->FLOOKUP(locals s)(strlit "n")=Some(ValWord w0) ->
FLOOKUP(locals s)(strlit "p")=Some(ValWord pv) ->evaluate(While dl_g dl_B,s)=(r,t) ->
(forall v,r=Some(Return v) ->exists w,v=ValWord w /\1<=w2n w<=w2n w0) /\
(r=None ->forall j,j<w2n w0 ->memory s(pv+n2w(8*j))%w=panSem.Word(n2w 0)).
Proof.
induction k as[|k IH];intros s t r w0 pv Wk Ln Lp E;
(destruct(while_step _ _ _ _ _ E)as[(w & G & -> & -> & ->)|[(w & G & Nz & C & r1 & u1 & B & Cases)|(Nn & Nr)]];
[split;[intros v D;discriminate D|intros _ j Lj;cbn[dl_g eval]in G;rewrite Ln in G;injection G as G;cbn[asm.word_cmp]in G;
destruct(word_lo(n2w 0)w0)eqn:Lo;[vm_compute in G;discriminate G|];
destruct(N.eq_dec(w2n w0)0)as[Z|Z];[lia|exfalso;assert(Q:word_lo(n2w 0)w0=true)by(apply(proj2(WORD_LO _ _));change(w2n(n2w 0:word 64))with 0;lia);rewrite Q in Lo;discriminate Lo]]
| |split;[intros v D;exfalso;exact(Nr v D)|intros D;contradiction]]).
- exfalso;cbn[dl_g eval]in G;rewrite Ln in G;injection G as G;cbn[asm.word_cmp]in G.
assert(Z:w0=n2w 0)by(apply w2n_11;rewrite Wk;reflexivity);subst w0.
destruct(word_lo(n2w 0)(n2w 0))eqn:Lo;[apply WORD_LO in Lo;lia|subst w;exact(Nz eq_refl)].
-  
assert(Hk:N.of_nat(S k)<dimword 64)by(rewrite<-Wk;apply w2n_lt).
assert(W0:w0=n2w(N.of_nat(S k)))by(rewrite<-Wk,n2w_w2n;reflexivity).
set(x:=dec_clock s)in B.
assert(Lnx:FLOOKUP(locals x)(strlit "n")=Some(ValWord w0))by exact Ln.
assert(Lpx:FLOOKUP(locals x)(strlit "p")=Some(ValWord pv))by exact Lp.
assert(Ea:eval x Yclx=Some(ValWord(pv+n2w(8*N.of_nat k))%w)).
{ cbn[Yclx eval extra.OPT_MMAP];rewrite Lnx,Lpx;cbn.
rewrite W0,YhdZ by lia;rewrite !(proj1 WORD_ADD_0),word_mul_n2w;replace((N.of_nat(S k)-1)*8)with(8*N.of_nat k)by lia;reflexivity. }
destruct(eval x(panLang.Load One Yclx))as[lv|]eqn:Ev.
2:{  
unfold dl_B in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite ?fix_clock_evaluate in B.
destruct(evaluate(If _ _ _,x))as[rI uI]eqn:BI;destruct(YbfV _ _ _ _ _ _ BI)as[(gw & Gw & _)|(-> & ->)].
- rewrite cmp_eq,Ev in Gw;discriminate Gw.
- injection B as <- <-;destruct Cases as[([D|D] & _)|[(D & _)|(_ & _ & _ & -> & ->)]];try discriminate D.
split;[intros v D;discriminate D|intros D;discriminate D]. }
destruct(YWb x Yclx _ lv Ea Ev)as(cv & -> & Mc).
assert(Gc:eval x(Cmp asm.NotEqual(panLang.Load One Yclx)(Const(n2w 0)))=Some(ValWord(if negb(bool_decide(cv=n2w 0))then n2w 1 else n2w 0))).
{ rewrite cmp_eq,Ev;reflexivity. }
unfold dl_B in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite ?fix_clock_evaluate in B.
destruct(evaluate(If _ _ _,x))as[rI uI]eqn:BI;destruct(YbfV _ _ _ _ _ _ BI)as[(gw & Gw & BI')|(-> & ->)].
2:{ injection B as <- <-;destruct Cases as[([D|D] & _)|[(D & _)|(_ & _ & _ & -> & ->)]];try discriminate D.
split;[intros v D;discriminate D|intros D;discriminate D]. }
rewrite Gc in Gw;injection Gw as <-.
destruct(bool_decide(cv=n2w 0))eqn:Zc;cbn[negb]in BI'.
+  
apply bool_decide_spec in Zc;subst cv.
assert(Ng:negb(bool_decide((n2w 0:word 64)=n2w 0))=false)by(rewrite bool_decide_eq_true_2 by reflexivity;reflexivity).
rewrite Ng in BI';destruct(Yldm _ _ _ BI')as(-> & ->).
assert(Es:eval x(Op asm.Sub[Var Local(strlit "n");Const(n2w 1)])=Some(ValWord(w0-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Lnx;reflexivity).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite Es in B.
destruct(is_valid_value _ _ _ _);[injection B as <- <-|injection B as <- <-;
destruct Cases as[([D|D] & _)|[(D & _)|(_ & _ & _ & -> & ->)]];try discriminate D;split;[intros v D;discriminate D|intros D;discriminate D]].
destruct Cases as[(_ & Ew)|[(D & _)|(D & _)]];[|discriminate D|contradiction(D eq_refl)].
set(x':=set_var _ _ x)in Ew.
assert(Wk':w2n(w0-n2w 1)%w=N.of_nat k)by(rewrite W0,YhdZ,w2n_n2w,N.mod_small by lia;lia).
assert(Lnx':FLOOKUP(locals x')(strlit "n")=Some(ValWord(w0-n2w 1)%w)).
{ unfold x';rewrite Yni;reflexivity. }
assert(Lpx':FLOOKUP(locals x')(strlit "p")=Some(ValWord pv))by(unfold x';rewrite Ysw by discriminate;exact Lpx).
destruct(IH x' t r _ pv Wk' Lnx' Lpx' Ew)as(Ir & In).
split.
* intros v D;destruct(Ir v D)as(wr & -> & Bw);exists wr;split;[reflexivity|lia].
* intros D j Lj;destruct(N.eq_dec j(N.of_nat k))as[->|Nj];[exact Mc|].
change(memory s)with(memory x');apply In;[exact D|lia].
+  
assert(Ng:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by(rewrite bool_decide_eq_false_2;[reflexivity|intro Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q]).
cbn in BI';rewrite ?Ng in BI';destruct(return_var _ _ _ _ _ Lnx BI')as[->| ->].
* injection B as <- <-;destruct Cases as[([D|D] & _)|[(D & _)|(_ & _ & _ & -> & ->)]];try discriminate D.
split;[intros v D;injection D as <-;exists w0;split;[reflexivity|lia]|intros D;discriminate D].
* injection B as <- <-;destruct Cases as[([D|D] & _)|[(D & _)|(_ & _ & _ & -> & ->)]];try discriminate D.
split;[intros v D;discriminate D|intros D;discriminate D].
Qed.
Lemma YkM4 {F}(x y:state 64 F)c r:evaluate(panLang.Return(Const c),x)=(r,y) ->r=Some(Return(ValWord c)) \/r=Some Error.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);injection E as <- _;auto.
Qed.
 
Theorem Yiug {F}(s t:state 64 F)n0 pv v:FLOOKUP(locals s)(strlit "n")=Some(ValWord n0) ->
FLOOKUP(locals s)(strlit "p")=Some(ValWord pv) ->evaluate(Yh guestFn_digits_len,s)=(Some(Return v),t) ->
exists w,v=ValWord w /\w2n w<=w2n n0 /\(w2n w=0 ->forall j,j<w2n n0 ->memory s(pv+n2w(8*j))%w=panSem.Word(n2w 0)).
Proof.
intros Ln Lp E;rewrite dl_shape in E.
assert(Wk:w2n n0=N.of_nat(N.to_nat(w2n n0)))by lia.
destruct(YKd _ _ _ _ _ E)as[El|(m & El & Er)].
- destruct(YfRJ _ s t _ n0 pv Wk Ln Lp El)as(R & _).
destruct(R v eq_refl)as(w & -> & Bw);exists w;split;[reflexivity|split;[lia|intro Z;lia]].
- destruct(YfRJ _ s m _ n0 pv Wk Ln Lp El)as(_ & Z).
destruct(YkM4 _ _ _ _ Er)as[Q|Q];[injection Q as ->|discriminate Q].
exists(n2w 0);split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|intros _;exact(Z eq_refl)]].
Qed.
End QDn.

Module Qzo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition isWR f:=isW3 f || bool_decide(f=strlit "bn_divmnu").
Definition nm(f:string)(g:funname):bool:=bool_decide(g=strlit f).
Definition prelR(f:funname):list(nat*plin):=
if nm "memzero" f then[(0%nat,(0%Z,[(1%nat,1%Z)]))]
else if nm "memcpy" f then[(0%nat,(0%Z,[(2%nat,1%Z)]))]
else if nm "buffer_read" f then[(4%nat,(0%Z,[(3%nat,1%Z)]))]
else if nm "st_be64" f then[(0%nat,(8%Z,[]))]
else if nm "st_be32" f then[(0%nat,(4%Z,[]))]
else if nm "u256_to_be32" f then[(1%nat,(32%Z,[]))]
else if nm "keccak256" f then[(2%nat,(32%Z,[]))]
else if nm "divmnu" f then[(0%nat,(128%Z,[]));(1%nat,(64%Z,[]))]
else if nm "sha256" f then[(2%nat,(32%Z,[]))]
else if nm "ripemd160" f then[(2%nat,(20%Z,[]))]
else if nm "bn_divmnu" f then[(0%nat,(0%Z,[(3%nat,8%Z)]));(1%nat,(0%Z,[(5%nat,8%Z)]));(6%nat,(8%Z,[(3%nat,8%Z)]));(7%nat,(0%Z,[(5%nat,8%Z)]))]
else if nm "bn_mod" f then[(4%nat,(0%Z,[(3%nat,8%Z)]));(5%nat,(0%Z,[(1%nat,8%Z)]));(6%nat,(8%Z,[(1%nat,8%Z)]));(7%nat,(0%Z,[(3%nat,8%Z)]))]
else if nm "bn_mul" f then[(4%nat,(0%Z,[(1%nat,8%Z);(3%nat,8%Z)]))]
else if nm "bn_from_be" f then[(2%nat,(6%Z,[(1%nat,2%Z)]))]
else if nm "bn_to_be" f then[(2%nat,(0%Z,[(3%nat,1%Z)]))]
else if nm "modexp" f then[(6%nat,(0%Z,[(5%nat,1%Z)]))]
else[].
Definition prrR(f:funname):list plin:=
if nm "bn_divmnu" f then[(0%Z,[(5%nat,1%Z);(3%nat,(-1)%Z)]);(1%Z,[(5%nat,(-1)%Z)]);((-4096)%Z,[(3%nat,1%Z)])]else[].
Definition rrelR(f:funname):list(plin*Z):=
if nm "digits_len" f then[((0%Z,[(1%nat,(-1)%Z)]),1%Z)]
else if nm "max" f then[((0%Z,[(0%nat,1%Z)]),(-1)%Z);((0%Z,[(1%nat,1%Z)]),(-1)%Z)]else[].
Definition retsR(f:funname)(args:list(exp 64))(ie:ienv):option(N*N):=
if nm "min" f then retsM f args ie
else if nm "max" f then match args with[x;y]=>match lbi ie[]x,lbi ie[]y with Some(lx,hx),Some(ly,hy)=>Some(N.max lx ly,N.max hx hy) |_,_=>None end |_=>None end
else if nm "digits_len" f then match args with[_;n]=>match lbi ie[]n with Some(_,hn)=>Some(0,hn) |None=>None end |_=>None end
else None.
Definition ivR(f:funname):list(nat*(N*N)):=
if nm "modexp" f then[(1%nat,(0,1024));(5%nat,(0,1024))]
else if nm "bn_from_be" f then[(1%nat,(0,4096))]
else if nm "bn_to_be" f then[(3%nat,(0,4096))]
else if nm "bn_mul" f then[(1%nat,(0,4096));(3%nat,(0,4096))]
else if nm "bn_mod" f then[(1%nat,(0,4096));(3%nat,(1,4096))]
else[].
Fixpoint reachR(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with[]=>seen
| f::rest=>if memb f seen then reachR n seen rest else if isWR f then reachR n seen rest else reachR n(f::seen)(callees(bodyof f)++rest)end end.
Definition rS:=filter(fun f=>negb(isWR f))(reachR 5000[] [mR]).
Definition rT:=iter3 30 rS[].
Definition ralts(f:funname):list(list(nat*N)*list(nat*(N*N))):=[(tlook rT f,ivR f)].
Example b7_ok:chkR isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR[] [] ([],[]) [] [] (bodyof mR)=true /\
forallb(fcheckR isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR)rS=true /\root_keeps(bodyof mR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Strategy opaque[rS rT ralts].
Example prelR_divmnu:prelR(strlit "bn_divmnu")=[(0%nat,(0%Z,[(3%nat,8%Z)]));(1%nat,(0%Z,[(5%nat,8%Z)]));(6%nat,(8%Z,[(3%nat,8%Z)]));(7%nat,(0%Z,[(5%nat,8%Z)]))].
Proof. vm_compute;reflexivity. Qed.
Example prrR_divmnu:prrR(strlit "bn_divmnu")=[(0%Z,[(5%nat,1%Z);(3%nat,(-1)%Z)]);(1%Z,[(5%nat,(-1)%Z)]);((-4096)%Z,[(3%nat,1%Z)])].
Proof. vm_compute;reflexivity. Qed.
Lemma Ya0a(v:panSem.v 64):shape_of v=One ->exists w,v=ValWord w.
Proof. intro Q;destruct v as[wl|xs|nm xs];[destruct wl as[w];exists w;reflexivity|cbn in Q;discriminate Q|cbn in Q;discriminate Q]. Qed.
Lemma Ye2A {F}(s:state 64 F):YYB[]s.
Proof. intros L[]. Qed.
Example max_decl:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],
(Seq(If(Cmp asm.Lower(Var Local(strlit "b"))(Var Local(strlit "a")))(panLang.Return(Var Local(strlit "a")))panLang.Skip)(panLang.Return(Var Local(strlit "b"))),One)).
Proof. vm_compute;reflexivity. Qed.
Example dl_decl:FLOOKUP Yi(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_digits_len,One)).
Proof. vm_compute;reflexivity. Qed.
 
Lemma entry2 {F}(s:state 64 F)f x y b0 args vs body ls rt:code s=Yi ->FLOOKUP Yi f=Some([(x,One);(y,One)],(b0,One)) ->
extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
exists wa wb,vs=[ValWord wa;ValWord wb] /\body=b0 /\ls=(FEMPTY |++ list.ZIP([x;y],[ValWord wa;ValWord wb])).
Proof.
intros C D Av(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C,D in L.
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Rel);apply bool_decide_spec in Rel.
pose proof(YNu _ _ Rel)as RL;destruct vs as[|va[|vb[|vc r]]];cbn in RL;try discriminate RL.
pose proof(YaxX _ _ 0 _ _ Rel eq_refl eq_refl)as Sa;pose proof(YaxX _ _ 1 _ _ Rel eq_refl eq_refl)as Sb;cbn in Sa,Sb.
destruct(Ya0a va(eq_sym Sa))as(wa & ->);destruct(Ya0a vb(eq_sym Sb))as(wb & ->).
exists wa,wb;split;[reflexivity|split;reflexivity].
Qed.
Lemma max_spec {F}(s:state 64 F)args vs body ls rt val u:code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->
entry_call s(strlit "max")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
exists wa wb w,vs=[ValWord wa;ValWord wb] /\val=ValWord w /\w2n wa<=w2n w /\w2n wb<=w2n w /\(w=wa \/w=wb).
Proof.
intros C Av En Ev;destruct(entry2 s _ _ _ _ args vs body ls rt C max_decl Av En)as(wa & wb & -> & -> & ->).
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in Ev end.
assert(La:FLOOKUP(locals en)(strlit "a")=Some(ValWord wa))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lb:FLOOKUP(locals en)(strlit "b")=Some(ValWord wb))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev;rewrite ?fix_clock_evaluate in Ev.
destruct(evaluate(If(Cmp asm.Lower(Var Local(strlit "b"))(Var Local(strlit "a")))(panLang.Return(Var Local(strlit "a")))panLang.Skip,en))as[[r|]m]eqn:Ei.
- injection Ev as -> _.
rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wb wa)eqn:Lo;cbn in Ei.
+ destruct(Yly en m(Var Local(strlit "a"))wa val La Ei)as(-> & _).
apply WORD_LO in Lo;exists wa,wb,wa;repeat split;[lia|lia|left;reflexivity].
+ rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;discriminate Ei.
- rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La,Lb in Ei;cbn[asm.word_cmp ValWord]in Ei.
destruct(word_lo wb wa)eqn:Lo;cbn in Ei.
+ exfalso;rewrite evaluate_eqn in Ei;cbn[evaluate_body eval]in Ei;rewrite La in Ei;destruct(_<=?_)in Ei;discriminate Ei.
+ rewrite evaluate_eqn in Ei;cbn[evaluate_body]in Ei;injection Ei as <-.
destruct(Yly en u(Var Local(strlit "b"))wb val Lb Ev)as(-> & _).
assert(N:w2n wa<=w2n wb)by(apply N.nlt_ge;intro Q;rewrite(proj2(WORD_LO wb wa)Q)in Lo;discriminate Lo).
exists wa,wb,wb;repeat split;[lia|lia|right;reflexivity].
Qed.
Lemma YfRK {F}(s:state 64 F)args vs body ls rt val u:code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->
entry_call s(strlit "digits_len")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
exists wp wn w,vs=[ValWord wp;ValWord wn] /\val=ValWord w /\w2n w<=w2n wn.
Proof.
intros C Av En Ev;destruct(entry2 s _ _ _ _ args vs body ls rt C dl_decl Av En)as(wp & wn & -> & -> & ->).
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in Ev end.
assert(Lp:FLOOKUP(locals en)(strlit "p")=Some(ValWord wp))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals en)(strlit "n")=Some(ValWord wn))by(unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yiug en u wn wp val Ln Lp Ev)as(w & -> & B & _).
exists wp,wn,w;auto.
Qed.
Lemma retsR_sound {F}(s:state 64 F)f args body ls rt val u ie lo hi:code s=Yi ->iok ie s ->retsR f args ie=Some(lo,hi) ->
QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Proof.
intros C Ii R En Ev;unfold retsR in R.
destruct(nm "min" f)eqn:Fm;[exact(YjH3 s f args body ls rt val u ie lo hi C Ii R En Ev)|].
pose proof En as(vs & Av & _).
destruct(nm "max" f)eqn:Fx.
- apply bool_decide_spec in Fx;subst f;destruct args as[|x[|y[|z rest]]];try discriminate R.
destruct(lbi ie[]x)as[[lx hx]|]eqn:Bx;[|discriminate R];destruct(lbi ie[]y)as[[ly hy]|]eqn:By;[|discriminate R];injection R as <- <-.
destruct(max_spec s _ vs body ls rt val u C Av En Ev)as(wa & wb & w & -> & -> & Ba & Bb & Ew).
cbn in Av;destruct(eval s x)as[vx|]eqn:Ex;[|discriminate Av];destruct(eval s y)as[vy|]eqn:Ey;[|discriminate Av];injection Av as -> ->.
destruct(YcqW ie[]s x lx hx _ Ii(Ye2A s)Bx Ex)as(xa & Qx & Bxa);injection Qx as <-.
destruct(YcqW ie[]s y ly hy _ Ii(Ye2A s)By Ey)as(xb & Qy & Byb);injection Qy as <-.
exists w;split;[reflexivity|];destruct Ew as[->| ->];lia.
- destruct(nm "digits_len" f)eqn:Fd;[|discriminate R].
apply bool_decide_spec in Fd;subst f;destruct args as[|x[|y[|z rest]]];try discriminate R.
destruct(lbi ie[]y)as[[ly hy]|]eqn:By;[|discriminate R];injection R as <- <-.
destruct(YfRK s _ vs body ls rt val u C Av En Ev)as(wp & wn & w & -> & -> & Bw).
cbn in Av;destruct(eval s x)as[vx|]eqn:Ex;[|discriminate Av];destruct(eval s y)as[vy|]eqn:Ey;[|discriminate Av];injection Av as -> ->.
destruct(YcqW ie[]s y ly hy _ Ii(Ye2A s)By Ey)as(xb & Qy & Byb);injection Qy as <-.
exists w;split;[reflexivity|lia].
Qed.
Lemma rrelR_sound {F}(s:state 64 F)f args vs body ls rt val u:code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrelR f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Proof.
intros C Av En Ev pb I;unfold rrelR in I.
destruct(nm "digits_len" f)eqn:Fd.
- apply bool_decide_spec in Fd;subst f.
destruct(YfRK s args vs body ls rt val u C Av En Ev)as(wp & wn & w & -> & -> & B).
destruct I as[<-|[]];exists w;eexists;split;[reflexivity|split;[reflexivity|cbn[fst snd];lia]].
- destruct(nm "max" f)eqn:Fx;[|destruct I].
apply bool_decide_spec in Fx;subst f.
destruct(max_spec s args vs body ls rt val u C Av En Ev)as(wa & wb & w & -> & -> & Ba & Bb & _).
destruct I as[<-|[<-|[]]];exists w;eexists;(split;[reflexivity|split;[reflexivity|cbn[fst snd];lia]]).
Qed.
Section Closed7.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Lemma YbCy f:memb f rS=true ->fcheckR isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR f=true.
Proof. intro M;pose proof(proj1(proj2 b7_ok))as A;rewrite forallb_forall in A;exact(A f(YqT f _ M)). Qed.
Lemma b7_HG q(u:state 64 F):reached(bodyof mR)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof mR)start C(proj2(proj2 b7_ok))Start q u). Qed.
Lemma okH7:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok7:sok[]start.
Proof. intros x sh G;discriminate G. Qed.


Theorem Yciw b0 e0 de dv(s:state 64 F)dst:act isWR(bodyof mR)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof.
exact(actR_byte isWR ralts _ statT retsR prelR prrR rrelR H(bodyof mR)start[] [] ([],[])C Hd HS HAall(proj1 b7_ok)b7_HG okH7(okR_nil H start)sok7
YbCy(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 de dv s dst).
Qed.
Theorem YbWi b0 e0 q(s:state 64 F)f args vs:act isWR(bodyof mR)start b0 e0 q s ->YJ q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prelR f) ->YQT H jp vs) /\(forall P,In P(prrR f) ->Ybww P vs).
Proof.
exact(actR_wcall isWR ralts _ statT retsR prelR prrR rrelR H(bodyof mR)start[] [] ([],[])C Hd HS HAall(proj1 b7_ok)b7_HG okH7(okR_nil H start)sok7
YbCy(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 q s f args vs).
Qed.
Lemma YbwD vs:pvt vs[]=Some 0%Z.
Proof. reflexivity. Qed.
Lemma YbwC vs i a r w:nth_error vs i=Some(ValWord w) ->pvt vs((i,a)::r)=option_map(fun t=>a*Z.of_N(w2n w)+t)%Z(pvt vs r).
Proof. intro N;cbn[pvt];rewrite N;destruct(pvt vs r);reflexivity. Qed.
Lemma zm1 x:match x with Z0=>Z0 |Z.pos y=>Z.pos y |Z.neg y=>Z.neg y end=x.
Proof. destruct x;reflexivity. Qed.


Ltac pvs Q:=cbv beta iota delta[pval fst snd]in Q;repeat(erewrite YbwC in Q by reflexivity);rewrite YbwD in Q;cbv beta iota delta[option_map fst snd]in Q;apply(f_equal(fun o=>match o with Some z=>z |None=>0%Z end))in Q;cbv beta iota in Q;rewrite<-Q in *.
 
Theorem Ycix b0 e0 q(s:state 64 F)args vq vr vu vm vv vn vun vvn:act isWR(bodyof mR)start b0 e0 q s ->YJ q(strlit "bn_divmnu")args ->
extra.OPT_MMAP(eval s)args=Some[vq;vr;vu;vm;vv;vn;vun;vvn] ->
exists m n,vm=ValWord m /\vn=ValWord n /\w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,vq=ValWord p ->w2n p+8*w2n m<=H) /\(forall p,vr=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,vun=ValWord p ->w2n p+8*w2n m+8<=H) /\(forall p,vvn=ValWord p ->w2n p+8*w2n n<=H).
Proof.
intros A Here Av;destruct(YbWi b0 e0 q s _ args _ A Here Av)as(Pr & Pq);rewrite prelR_divmnu in Pr;rewrite prrR_divmnu in Pq.
destruct(Pq _(or_introl eq_refl))as(pv & Pv & B).
destruct vm as[[m]| |],vn as[[n]| |];try(cbn in Pv;discriminate Pv).
pvs Pv.
destruct(Pq _(or_intror(or_introl eq_refl)))as(pv1 & Pv1 & B1);pvs Pv1.
destruct(Pq _(or_intror(or_intror(or_introl eq_refl))))as(pv2 & Pv2 & B2);pvs Pv2.
exists m,n;split;[reflexivity|split;[reflexivity|]];split;[lia|split;[lia|split;[lia|]]].
split;[|split;[|split]];intros p ->.
- destruct(Pr _(or_introl eq_refl)p eq_refl)as(pv3 & Pw & Bp);pvs Pw;lia.
- destruct(Pr _(or_intror(or_introl eq_refl))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;lia.
- destruct(Pr _(or_intror(or_intror(or_introl eq_refl)))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;lia.
- destruct(Pr _(or_intror(or_intror(or_intror(or_introl eq_refl))))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;lia.
Qed.


End Closed7.
End Qzo.

Module QRa.
Import Base Classical.
Import words.
Import list.
Import panLang.
Import panSem.
Import Qh7 QmX Qa3 Ql5 Qcw.

Open Scope N_scope.

 
Fixpoint ev_stores_fit(se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_fit se a && ev_stores_fit se b
|While _ b=>ev_stores_fit se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_fit((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_fit(srem key se)b
|Store dst value=>match Yi5 dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>w2n offset+8*count<=?280
|None=>false
end
end
|_=>true
end.

Local Lemma YiDI {F} p(s:state 64 F)q u se:
ev_stores_fit se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_fit se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_fit]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YDD _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YEb(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YEb(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y6G se s _ key Shape);intros x Apart.
rewrite YgK by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YDD se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma YiDH {F} root(start s:state 64 F)se p:
ev_stores_fit se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_fit se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YiDI a u b t se' Ok Exact Edge).
Qed.

Theorem YdDH {F} root(start s:state 64 F)se dst value offset v:
ev_stores_fit se root=true ->sok se start ->
lreach root start(Store dst value)s ->
Yi5 dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=280.
Proof.
intros Check Shape At Offset Value.
destruct(YiDH root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_fit]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Yaik se' s value v count Exact Value Size).
apply N.leb_le;exact Test.
Qed.
End QRa.

Module QtL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbw QbU QpY Qaf QaV QJ Qao Qa3 QN QT.

Open Scope N_scope.
Local Opaque evaluate.

 
Definition resumable(r:option(result 64)):Prop:=
match r with None|Some panSem.Break|Some panSem.Continue=>True
|_=>Yaf r end.

Definition Ya4H(p:prog 64):bool:=
match p with
| Call(Some(_,Some(tag,_)))_ _=>bool_decide(tag=strlit "EvmErr")
|_=>true
end.

Definition local_store_frame {F}(a:word 64)(p:prog 64)(s:state 64 F):Prop:=
match p with
| Store e v=>forall dst value,eval s e=Some(ValWord dst) ->
eval s v=Some value ->misses_words a dst(flatten value)
| StoreByte e _=>forall dst,eval s e=Some(ValWord dst) ->a<>byte_align dst
|_=>True
end.

Local Lemma word_store_cell {F}(s t:state 64 F)e v r a:
local_store_frame a(Store e v)s ->evaluate(Store e v,s)=(r,t) ->
memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as <- <-;reflexivity].
destruct(eval s v)as[value|]eqn:Val;[|injection Run as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Store;injection Run as <- <-;[|reflexivity].
exact(YBi _ _ _ _ _ _(Frame dst value Dst Val)Store).
Qed.

Local Lemma byte_store_cell {F}(s t:state 64 F)e v r a:
local_store_frame a(StoreByte e v)s ->evaluate(StoreByte e v,s)=(r,t) ->
memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as <- <-;reflexivity].
destruct(eval s v)as[[[w]| | ]|];try solve[injection Run as <- <-;reflexivity].
pose proof(Frame dst Dst)as Apart.
unfold mem_store_byte in Run;destruct(memory s _)as[old];destruct(classical_dec _)in Run;
injection Run as <- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.

Definition YbVF {F} a p(s:state 64 F):Prop:=
forall r t,evaluate(p,s)=(r,t) ->resumable r ->memory t a=memory s a.
Definition YnE {F} a(s:state 64 F)body ls:Prop:=
forall r t,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->
Yaf r ->memory t a=memory s a.

Theorem YdSA {F} a p(s:state 64 F):
YoO p=true ->Ya4H p=true ->local_store_frame a p s ->
(forall q u,lchild p s q u ->YbVF a q u) ->
(forall f args body ls rt,YJ p f args ->QJ.entry_call s f args body ls rt ->
YnE a s body ls) ->
YbVF a p s.
Proof.
intros Checked Handler Stores Lexical Invoke r t E Flow.
destruct p;try solve[exact(f_equal(fun m=>m a)(YcBk _ _ _ _ _ _ E))|
exact(f_equal(fun m=>m a)(YcBj _ _ _ _ _ _ _ E))|
exact(word_store_cell s t _ _ _ a Stores E)|exact(byte_store_cell s t _ _ _ a Stores E)|
discriminate Checked].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>
destruct len;try discriminate Checked;apply bool_decide_spec in Checked;subst;
exact(f_equal(fun m=>m a)(YcGc _ _ _ _ _ _ _ E))end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as <- <-;reflexivity]|
match type of E with context[match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval s e)as[val|]eqn:V;[|injection E as <- <-;reflexivity].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:Run;injection E as <- <-.
exact(Lexical _ _(l_dec _ _ _ _ _ _ V S)_ _ Run Flow).
- destruct(evaluate(p1,s))as[[o|]u]eqn:Left.
+ injection E as <- <-;exact(Lexical _ _(l_seql _ _ _)_ _ Left Flow).
+ rewrite(Lexical _ _(l_seqr _ _ _ _ Left)_ _ E Flow).
exact(Lexical _ _(l_seql _ _ _)_ _ Left Logic.I).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(Lexical _ _(l_branch _ _ _ _ _ G))as Branch.
destruct(negb _);exact(Branch _ _ E Flow).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock s))as[o u]eqn:Run.
pose proof(Lexical _ _(l_wbody _ _ _ _ G Nz C)_ _ Run)as Body.
destruct o as[[]|];try solve[injection E as <- <-;exact(Body Flow)|
injection E as <- <-;exact(Body Logic.I)].
all:rewrite(Lexical _ _(l_wnext _ _ _ _ _ _ G Nz C Run ltac:(auto))_ _ E Flow);
exact(Body Logic.I).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as <- <-;contradiction].
pose proof(Invoke _ _ _ _ _(conj eq_refl eq_refl)Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];
try solve[injection E as <- <-;contradiction].
+ destruct(negb _)in E;[injection E as <- <-;contradiction|].
destruct o as[[[[kind key]|]caught]|];try solve[injection E as <- <-;exact(Body Logic.I)].
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;
[destruct kind;exact(Body Logic.I)|contradiction].
+ destruct o as[[dst[[label[key handler]]|]]|];try solve[injection E as <- <-;exact(Body Flow)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|
injection E as <- <-;exact(Body Flow)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_&&_)%bool eqn:OK in E;[|injection E as <- <-;contradiction].
cbn[Ya4H]in Handler;apply bool_decide_spec in Handler.
apply andb_true_iff in OK as[T V];apply bool_decide_spec in T.
exact(eq_trans(Lexical _ _(l_handler _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh T V)_ _ E Flow)
(Body Handler)).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as <- <-;contradiction].
pose proof(Invoke _ _ _ _ _(conj eq_refl eq_refl)Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];
try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body Flow)].
destruct(_&&_)%bool eqn:OK in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in OK as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(eq_trans(Lexical _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)_ _ Tail Flow)(Body Logic.I)).
Qed.
End QtL.

Module QEh.
Import Base Classical.
Import words.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QtL Qh7 Qbw QbU Qnp Qcr QdP Ql1 QN QT Qax Qa3 QJ Qaf Qao.

Open Scope N_scope.
Local Opaque evaluate.

Section ActivationFrame.
Context {F:Type}(summary:funname->bool)(root:prog 64)(start:state 64 F)(a:word 64).
Hypothesis code_fixed:code start=Yi.
Hypothesis checked:YoO root=true.
Hypothesis handlers:forall p s,reached root start p s ->Ya4H p=true.
Hypothesis stores:forall b en p s,act summary root start b en p s ->local_store_frame a p s.
Hypothesis calls:forall b en p s f args body ls rt,
act summary root start b en p s ->YJ p f args ->summary f=true ->
QJ.entry_call s f args body ls rt ->YnE a s body ls.

Local Lemma Yhv7(x:prog 64*state 64 F):
forall b en,act summary root start b en(fst x)(snd x) ->YbVF a(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros b en At.
pose proof(Yjv summary _ _ _ _ _ _ At)as Visit.
refine(YdSA a p s(Y0a _ _ _ _ code_fixed checked Visit)
(handlers p s Visit)(stores b en p s At)_ _).
- intros q t Step.
exact(IH(q,t)(YLd _ _ _ _(YwQ _ _ _ _ Step))
b en(act_step summary _ _ _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
destruct(summary f)eqn:Kind;[exact(calls b en p s f args body ls rt At Here Kind Entry)|].
set(entry:=set_locals ls(dec_clock s)).
assert(Callee:act summary root start body entry body entry).
{ exact(act1 summary root start b en p s f args body ls rt body entry
At Here Kind Entry(lr0 _ _)). }
pose proof(call_child p s f args body ls rt Here Entry)as Step.
pose proof(IH(body,entry)(YLd _ _ _ _ Step)body entry Callee)as Post.
intros r t Run Flow;apply(Post r t Run).
destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Theorem YaFb:YbVF a root start.
Proof. exact(Yhv7(root,start)root start(act0 _ _ _ _ _(lr0 _ _))). Qed.
End ActivationFrame.

 
Local Fixpoint precompile_closure(fuel:nat)(seen pending:list funname):list funname:=
match fuel,pending with
|S rest,f::tail=>
if memb f seen then precompile_closure rest seen tail
else precompile_closure rest(f::seen) (callees(Qcr.bodyof f)++tail)
|_,_=>seen
end.
Definition YYn :=
let names:=precompile_closure 5000[]YaYa in
fun f=>memb f names.
Local Definition YhlT p:=negb(Ya4H p).
Local Example precompile_sites_checked:
forallb(YaE YhlT YYn)(functions guestAst)=true /\
forallb YYn YaYa=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Strategy opaque[YYn].
Local Opaque Yi.

Lemma YbMg f:
Yoh f=true ->YYn f=true.
Proof.
intro Name;unfold Yoh in Name;apply existsb_exists in Name as(g & In & Same).
apply bool_decide_spec in Same;subst g.
exact(proj1(forallb_forall _ _)(proj2 precompile_sites_checked)f In).
Qed.

Theorem Yb6C {F}(s:state 64 F)f args body ls rt:
code s=Yi ->Yoh f=true ->QJ.entry_call s f args body ls rt ->
forall p u g actual,reached body(set_locals ls(dec_clock s))p u ->YJ p g actual ->
YYn g=true.
Proof.
intros Code Name Entry p u g actual Visit Here.
pose proof(proj1 precompile_sites_checked)as Closed.
pose proof(YbMg f Name)as Allowed.
assert(Ce:code(set_locals ls(dec_clock s))=Yi)by exact Code.
assert(Safe:excludes_site YhlT YYn p=true).
{ clear Here;induction Visit.
- exact(Yeh _ _ Closed _ _ _ _ _ _ Code Entry Allowed).
- exact(YDk _ _ Closed _ _ _ _(YN _ _ Ce _ _ Visit)H IHVisit). }
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
all:cbn[excludes_site]in Safe;apply andb_true_iff in Safe as[_ Safe].
- destruct o as[[dst[[tag[key handler]]|]]|];try exact Safe;apply andb_true_iff in Safe;tauto.
- apply andb_true_iff in Safe;tauto.
Qed.

Theorem YaC2 {F}(s:state 64 F)f args body ls rt:
code s=Yi ->Yoh f=true ->QJ.entry_call s f args body ls rt ->
forall p u,reached body(set_locals ls(dec_clock s))p u ->Ya4H p=true.
Proof.
intros Code Name Entry p u Visit.
destruct precompile_sites_checked as(Closed & Known).
assert(Allowed:YYn f=true).
{ unfold Yoh in Name;apply existsb_exists in Name as(g & In & Same).
apply bool_decide_spec in Same;subst g;exact(proj1(forallb_forall _ _)Known f In). }
pose proof(Yeh _ _ Closed _ _ _ _ _ _ Code Entry Allowed)as Checked.
apply Bool.negb_false_iff.
exact(YaT _ _ Closed body(set_locals ls(dec_clock s))p u Code Checked Visit).
Qed.
End QEh.

Module QAP.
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
Import QRa QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

Local Example precompile_field_table:
forallb(fun item=>negb(YYn(fst item)) ||
ev_stores_fit(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example precompile_active_table:
forallb Yme YaYa=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[YYn].

Local Lemma YfTZ {F}(s:state 64 F)f args body ls rt:
code s=Yi ->YYn f=true ->
QJ.entry_call s f args body ls rt ->ev_stores_fit(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_field_table _
(QnV.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Theorem YBm {F}(caller:state 64 F)f args body ls rt ev:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
forall p u,reached body(set_locals ls(dec_clock caller))p u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Name Entry Active p u Visit.
assert(Allowed:Yme f=true).
{ unfold Yoh in Name;apply existsb_exists in Name as(g & In & Same).
apply bool_decide_spec in Same;subst g;exact(proj1(forallb_forall _ _)precompile_active_table f In). }
pose proof(proj1 active_writer_table)as Closed.
pose proof(Yzm _ _ Closed _ _ _ _ _ _ Code Entry Allowed)as Keep.
pose proof(proj2(Yam _ _ Closed body(set_locals ls(dec_clock caller))
p u Code Keep Visit))as Same.
rewrite Same;exact Active.
Qed.

Theorem YaQl {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YG ev ->(w2n a<w2n ev \/w2n ev+280<=w2n a) ->
Yi5 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YBm caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(YafR u e offset ev dst Offset At Address).
apply(Ybe1 ev a(w2n offset)(flatten v)Record);[|exact Outside].
rewrite <-LENGTH_length.
destruct(YNI body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(YdDH body(set_locals ls(dec_clock caller))u(params f)e value offset v
(YfTZ caller f args body ls rt Code(YbMg f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YN body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(Yb6C caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(YdDH b(set_locals als(dec_clock s))u(params g)e value offset v
(YfTZ s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value).
Qed.

Theorem YlVp {F}
summary(caller:state 64 F)f args body ls rt ev a:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->
Yi5 dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->YJ site g actual ->summary g=true ->
QJ.entry_call s g actual pc ls0 sh0 ->YnE a s pc ls0) ->
YnE a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YaFb summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(YaC2 caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(Yi5 e)as[offset|]eqn:Place.
* exact(YaQl caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active(Yjv _ _ _ _ _ _ _ At)
Record Outside Place Address Value).
* apply YWe.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QAP.

Module Qb2G.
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
Import QZ QmX Qcw QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

 
Fixpoint ev_stores_avoid_handles(se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles se a && ev_stores_avoid_handles se b
|While _ b=>ev_stores_avoid_handles se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles(srem key se)b
|Store dst value=>match Yi5 dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((24<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma YiDB {F} p(s:state 64 F)q u se:
ev_stores_avoid_handles se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YDD _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YEb(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YEb(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y6G se s _ key Shape);intros x Apart.
rewrite YgK by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YDD se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma YiDw {F} root(start s:state 64 F)se p:
ev_stores_avoid_handles se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YiDB a u b t se' Ok Exact Edge).
Qed.

Theorem Ygh4 {F} root(start s:state 64 F)se dst value offset v:
ev_stores_avoid_handles se root=true ->sok se start ->
lreach root start(Store dst value)s ->
Yi5 dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YiDw root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_handles]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Yaik se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table:
forallb(fun item=>negb(YYn(fst item)) ||
ev_stores_avoid_handles(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[YYn].
Local Lemma YfTS {F}(s:state 64 F)f args body ls rt:
code s=Yi ->YYn f=true ->
QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table _
(QnV.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import QAP Q3q.
Theorem Ykdh {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YG ev ->((off=168 \/ off=176) \/ off=8 \/ off=16 \/ off=232) ->
Yi5 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YBm caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(YafR u e offset ev dst Offset At Address).
assert(Safe : w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YNI body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(Ygh4 body(set_locals ls(dec_clock caller))u(params f)e value offset v
(YfTS caller f args body ls rt Code(YbMg f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YN body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(Yb6C caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(Ygh4 b(set_locals als(dec_clock s))u(params g)e value offset v
(YfTS s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YaCJ;rewrite !Yq by
(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End Qb2G.

Module QCg.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QbU Qbw Qam QT QhY QWu QaV Qag.

Open Scope N_scope.
Local Opaque evaluate.

Definition Ya4Q f:bool:=List.existsb(fun n=>bool_decide(f=strlit n))
["alloc";"heap_mark";"heap_release";"trap_with"].
Local Definition YjVQ(p:prog 64):bool:=
match p with Store _ _|StoreByte _ _=>true|_=>false end.
Local Example heap_helper_store_check:
forallb(YaE YjVQ Ya4Q)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Theorem Ybss {F}(s:state 64 F)f args body ls rt:
code s=Yi ->Ya4Q f=true ->QJ.entry_call s f args body ls rt ->
forall a,YeI body(set_locals ls(dec_clock s))a.
Proof.
intros Code Helper Entry a.
pose proof(Yeh _ _ heap_helper_store_check _ _ _ _ _ _ Code Entry Helper)as Safe.
split.
- intros e value u dst v Visit _ _.
pose proof(YaT _ _ heap_helper_store_check body(set_locals ls(dec_clock s))_ _ Code Safe Visit)as NotStore.
discriminate NotStore.
- intros e value u dst Visit _.
pose proof(YaT _ _ heap_helper_store_check body(set_locals ls(dec_clock s))_ _ Code Safe Visit)as NotByte.
discriminate NotByte.
Qed.

Theorem Yani {F}(s t:state 64 F)f args body ls rt r:
code s=Yi ->Ya4Q f=true ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->
forall a,memory t a=memory s a.
Proof.
intros Code Helper Entry Run a.
exact(YgH body(set_locals ls(dec_clock s))a Code
(Ybss s f args body ls rt Code Helper Entry a)
(body,set_locals ls(dec_clock s))(reached_root _ _)
(checked_callee _ _ _ _ _ _ Code Entry)r t Run).
Qed.

Theorem Ya2W {F}(s t:state 64 F)args body ls rt r ev:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
QJ.entry_call s(strlit "charge_gas")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
forall a,a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory t a=memory s a.
Proof.
intros Code Active(vs & Args & Lookup & Tick)Run Flow a Gas Used.
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=
Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One))).
{ vm_compute;reflexivity. }
pose proof(Yai _ _ _ _ _ _ _ _ _ Code Decl Lookup)as ->.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Flow;try contradiction.
- exact(proj2(YI8(set_locals ls(dec_clock s))t ev ret Active Run)a Gas Used).
- exact(f_equal(fun x=>fst x a)
(Yafp(set_locals ls(dec_clock s))t tag payload Code Run)).
Qed.
End QCg.

Module QbXk.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qhn QvK Qh7 QJ Qao Qaf Qax QN QT Ql1 SiteEm QbU QbV Ql5 Qcr.
Import alignment.

Open Scope N_scope.
Local Opaque evaluate.

Definition YcAo:=map strlit["st_be32";"st_be64";"u256_to_be32"].
Local Definition YdU2:=strlit "bswap64"::YcAo.
Local Definition YbPh f:=memb f YdU2.
Local Definition YbyB f: list(nat*N):=
if bool_decide(f=strlit "st_be32")then[(0%nat,4)]
else if bool_decide(f=strlit "st_be64")then[(0%nat,8)]
else if bool_decide(f=strlit "u256_to_be32")then[(1%nat,32)]
else[].
Local Definition Yb4i(_:funname):bool:=false.
Local Definition YcYW(_:funname)(_:list(exp 64)):option(list(exp 64*N)):=None.

Local Definition YcYG(p:prog 64):bool:=
match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")
|Store dst _=>match Yi5 dst with Some _=>true|None=>false end
|_=>false
end.

Local Example scalar_check:
forallb(fcheck Yb4i YcYW YbyB YbPh[])YdU2=true /\
forallb(YaE YcYG YbPh)(functions guestAst)=true /\
forallb(fun f=>excludes_site YcYG YbPh(Qhn.bodyof f))YdU2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi guestAst.

Local Lemma Yk0a f args rs:
In f YcAo ->wreq1 f args=Some rs ->
forall j size e,In(j,size)(YbyB f) ->nth_error args j=Some e ->In(e,size)rs.
Proof.
cbn[YcAo map In];intros[<-|[<-|[<-|[]]]]Need j size e Item Operand.
all:destruct args as[|a[|b[|extra more]]];try discriminate Need.
- change(Some[(a,4)]=Some rs)in Need;injection Need as <-.
change((0%nat,4)=(j,size) \/False)in Item.
destruct Item as[[= <- <-]|[]].
injection Operand as <-;left;reflexivity.
- change(Some[(a,8)]=Some rs)in Need;injection Need as <-.
change((0%nat,8)=(j,size) \/False)in Item.
destruct Item as[[= <- <-]|[]].
injection Operand as <-;left;reflexivity.
- change(Some[(b,32)]=Some rs)in Need;injection Need as <-.
change((1%nat,32)=(j,size) \/False)in Item.
destruct Item as[[= <- <-]|[]].
injection Operand as <-;left;reflexivity.
Qed.

Theorem YbD4 {F}(s:state 64 F)f args body ls rt H rs:
In f YcAo ->code s=Yi ->entry_call s f args body ls rt ->
wreq1 f args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
scratchStart<=H ->H<dimword 64 ->
forall a,H<=w2n a ->YeI body(set_locals ls(dec_clock s))a.
Proof.
intros Writer Code Enter Need Fits Scratch Word a Above.
set(en:=set_locals ls(dec_clock s)).
assert(CodeEn:code en=Yi)by exact Code.
assert(Member:In f YdU2)by(right;exact Writer).
destruct scalar_check as(Checked & Closure & Roots).
assert(Contracts:forall g,YbPh g=true ->
fcheck Yb4i YcYW YbyB YbPh[]g=true).
{ intros g Allowed;apply(proj1(forallb_forall _ _)Checked).
exact(YqT _ _ Allowed). }
pose proof(proj1(forallb_forall _ _)Checked f Member)as Fn.
assert(Span:forall j k e addr,In(j,k)(YbyB f) ->
nth_error args j=Some e ->eval s e=Some(ValWord addr) ->w2n addr+k<=H).
{ intros j k e addr Item Arg Read;exact(Fits e k addr
(Yk0a f args rs Writer Need j k e Item Arg)Read). }
destruct(Qh7.entry_ok Yb4i YcYW YbyB YbPh[]H
s f args body ls rt Word Code Enter Fn Span)as(CheckedBody & Room & Shape).
pose proof(Qcr.entry_body s f args body ls rt Code Enter)as ExactBody;subst body.
pose proof(proj1(forallb_forall _ _)Roots f Member)as Exclusion.
assert(NoSpecial:forall p u,reached(Qhn.bodyof f)en p u ->
YcYG p=false).
{ intros p u At;exact(YaT _ _ Closure _ _ _ _ CodeEn Exclusion At). }
assert(NoAllocation:forall y sh arguments tail u,
reached(Qhn.bodyof f)en(DecCall y sh(strlit "alloc")arguments tail)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh arguments tail u At.
pose proof(NoSpecial _ _ At)as Excluded.
cbn[YcYG]in Excluded;discriminate Excluded. }
assert(NoStatics:forall p u,reached(Qhn.bodyof f)en p u ->okG H[]u).
{ intros p u _ key k addr Item;contradiction. }
assert(Ordinary:forall p u,reached(Qhn.bodyof f)en p u ->
exists b entry,act Yb4i(Qhn.bodyof f)en b entry p u).
{ intros p u At.
destruct(reached_split Yb4i _ _ _ _ At)
as[Plain|(b & entry & q & x & g & actual & bd & ls0 & sh & _ & _ & No & _)];
[exact Plain|discriminate No]. }
split.
- intros de dv u dst v At Address Value.
destruct(Ordinary _ _ At)as(b & entry & Active).
assert(Raw:Yi5 de=None).
{ pose proof(NoSpecial _ _ At)as Excluded;cbn[YcYG]in Excluded.
destruct(Yi5 de);[discriminate Excluded|reflexivity]. }
pose proof(Y67 Yb4i YcYW YbyB YbPh[]H
(Qhn.bodyof f)en(params f)(env0 YbyB f)CodeEn Word Scratch NoAllocation
CheckedBody NoStatics Room Shape Contracts b entry de dv u dst v Active Raw Address Value)as Bound.
apply YWe;lia.
- intros de dv u dst At Address.
destruct(Ordinary _ _ At)as(b & entry & Active).
pose proof(YbTm Yb4i YcYW YbyB YbPh[]H
(Qhn.bodyof f)en(params f)(env0 YbyB f)CodeEn Word Scratch NoAllocation
CheckedBody NoStatics Room Shape Contracts b entry de dv u dst Active Address)as Bound.
intro Same;apply(f_equal w2n)in Same;unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same;lia.
Qed.
End QbXk.

Module QFa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QtL QCg QvK QbXk QlG Qd7 QeV Qeq Qap Qbw QbU Ql1 SiteEm QJ QN QT.

Open Scope N_scope.

Lemma YEA {F}(s:state 64 F)f args body ls rt a:
code s=Yi ->QJ.entry_call s f args body ls rt ->
YeI body(set_locals ls(dec_clock s))a ->
YnE a s body ls.
Proof.
intros Code Entry Writes r t Run _.
exact(YgH body(set_locals ls(dec_clock s))a Code Writes
(body,set_locals ls(dec_clock s))(reached_root _ _)
(checked_callee _ _ _ _ _ _ Code Entry)r t Run).
Qed.

Definition YxO f:bool:=
Ya4Q f || memb f YcAo ||
memb f(map strlit["memzero";"memcpy";"buffer_read";"charge_gas"]).

Local Example buffer_read_quiet:Yeu(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem Yhag {F}(s:state 64 F)f args body ls rt ev a rs:
code s=Yi ->YxO f=true ->
QJ.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
YnE a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
unfold YxO in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(Yani s t f args body ls rt r Code Heap Entry Run a).
- apply(YEA s f args body ls rt a Code Entry).
exact(YbD4 s f args body ls rt scratchStart rs
(YqT _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply YqT in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo3 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo2 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(YcG s t(strlit "buffer_read")args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(YbVP s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(Ya2W s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite YvO in Eq
by(destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QFa.

Module QKo.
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
Import QRa QEh Qnp Qce Qah Qap Ql5 Qdc QJ Qaf QN QT Qh7 QtW Qa3 QbU QnV Qnx QtL Qbw Qao.

Open Scope N_scope.

Import Qb2G QAP QZ.
 
Definition Yaon(ev a:word 64) :=
(w2n a < w2n ev \/ w2n ev+280 <= w2n a) \/
(exists off, ((off=168 \/ off=176) \/ off=8 \/ off=16 \/ off=232) /\ a=(ev+n2w off)%w).

Theorem Yc2b {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YG ev ->Yaon ev a ->
Yi5 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Away|(i & Off & ->)]Offset Address Value.
- exact(YaQl caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Away Offset Address Value).
- exact(Ykdh caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem Ycv2 {F}
summary(caller:state 64 F)f args body ls rt ev a:
code caller=Yi ->Yoh f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaon ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->
Yi5 dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->YJ site g actual ->summary g=true ->
QJ.entry_call s g actual pc ls0 sh0 ->YnE a s pc ls0) ->
YnE a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YaFb summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(YaC2 caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(Yi5 e)as[offset|]eqn:Place.
* exact(Yc2b caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active(Yjv _ _ _ _ _ _ _ At)Record Outside Place Address Value).
* apply YWe.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import QtL QCg QvK QbXk QlG Qd7 QeV Qeq Qap Qbw QbU Ql1 SiteEm QJ QN QT.

Import QFa.
Local Example buffer_read_quiet:Yeu(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem Ybzu {F}(s:state 64 F)f args body ls rt ev a rs:
code s=Yi ->YxO f=true ->
QJ.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaon ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
YnE a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Beyond|(off & Handle & ->)].
{ exact(Yhag s f args body ls rt ev a rs Code Standard Entry Active Record Above Beyond Need Fits). }
set(a := (ev+n2w off)%w)in *.
unfold YxO in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(Yani s t f args body ls rt r Code Heap Entry Run a).
- apply(YEA s f args body ls rt a Code Entry).
exact(YbD4 s f args body ls rt scratchStart rs
(YqT _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply YqT in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo3 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(YEA s _ args body ls rt a Code Entry).
exact(Ybo2 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(YcG s t(strlit "buffer_read")args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(YbVP s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(Ya2W s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YvO in Eq
by(destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QKo.

Module QFI.
Import Base Classical.
Import list.
Import panLang.
Import panSem.
Import Qh7 Qcr QdP Qa3 QJ Qao Qaf QN Ql1 SiteEm.

Definition YboY
(summary:funname->bool)(root:prog 64)(helpers:list funname)
(target:funname)(accept:list(exp 64)->bool):bool:=
let bodies:=root::map Qcr.bodyof helpers in
forallb(fun b=>forallb(fun f=>summary f || memb f helpers)(callees b))bodies &&
forallb(fun b=>forallb accept(allcalls target b))bodies.

Local Lemma YfmZ {F}
summary root(start:state 64 F)helpers b entry p s:
code start=Yi ->
(forall bd f,In bd(root::map Qcr.bodyof helpers) ->
In f(callees bd) ->summary f=false ->In f helpers) ->
act summary root start b entry p s ->
In b(root::map Qcr.bodyof helpers) /\ lreach b entry p s.
Proof.
intros Code Closed.
induction 1 as[q u Local|b0 en site x f args bd ls rt q u At IH Here Ordinary Enter Path].
- exact(conj(or_introl eq_refl)Local).
- destruct IH as(InBody & Local).
pose proof(YN _ _ Code _ _(Yjv summary _ _ _ _ _ _ At))as SiteCode.
pose proof(entry_body x f args bd ls rt SiteCode Enter)as ->.
split;[right;apply in_map|exact Path].
apply(Closed b0 f InBody);[|exact Ordinary].
exact(YI6 _ _ _ _(lreach_sub _ _ _ _ Local)Here).
Qed.

Theorem YbTn {F}
summary root(start:state 64 F)helpers target accept b entry p s args:
code start=Yi ->
YboY summary root helpers target accept=true ->
act summary root start b entry p s ->
YJ p target args ->accept args=true.
Proof.
intros Code Check Active Here.
unfold YboY in Check.
apply andb_true_iff in Check as(Edges & Sites).
assert(Closed:forall bd f,In bd(root::map Qcr.bodyof helpers) ->
In f(callees bd) ->summary f=false ->In f helpers).
{ intros bd f Member Occurs Ordinary.
pose proof(proj1(forallb_forall _ _)Edges bd Member)as Body.
pose proof(proj1(forallb_forall _ _)Body f Occurs)as Allowed.
change(((summary f)||memb f helpers)=true)in Allowed.
rewrite Ordinary in Allowed;apply(YqT _ _ Allowed). }
destruct(YfmZ summary root start helpers b entry p s Code Closed Active)
as(Checked & Local).
exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Sites b Checked)
args(Yfo _ _ _ _ _ _ Local Here)).
Qed.

Definition YQd
(summary:funname->bool)(root:prog 64)(helpers:list funname)
(allowed:funname->bool):bool:=
let bodies:=root::map Qcr.bodyof helpers in
forallb(fun b=>forallb(fun f=>if summary f then allowed f else memb f helpers)(callees b))bodies.

Theorem YRu {F}
summary root(start:state 64 F)helpers allowed b entry p s f args:
code start=Yi ->
YQd summary root helpers allowed=true ->
act summary root start b entry p s ->YJ p f args ->summary f=true ->
allowed f=true.
Proof.
intros Code Check Active Here Summarized.
unfold YQd in Check.
assert(Closed:forall bd g,In bd(root::map Qcr.bodyof helpers) ->
In g(callees bd) ->summary g=false ->In g helpers).
{ intros bd g Member Occurs Ordinary.
pose proof(proj1(forallb_forall _ _)Check bd Member)as Body.
pose proof(proj1(forallb_forall _ _)Body g Occurs)as Allowed.
change((if summary g then allowed g else memb g helpers)=true)in Allowed.
rewrite Ordinary in Allowed;apply(YqT _ _ Allowed). }
destruct(YfmZ summary root start helpers b entry p s Code Closed Active)
as(Checked & Local).
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Check b Checked)f
(YI6 _ _ _ _(lreach_sub _ _ _ _ Local)Here))as Allowed.
change((if summary f then allowed f else memb f helpers)=true)in Allowed.
rewrite Summarized in Allowed;exact Allowed.
Qed.
End QFI.

Module QcXf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN Qpj Qr5 QdP QHh Qa3 Qcr Qbw QbU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QH3.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition YasL:=Yh guestFn_ripemd160_block.
Definition YeVG:renv:=[(strlit "rmd_x",128)].
Definition rb_env:renv:=[(strlit "hp",40)].
Definition rbC:=map strlit["rmd_f";"rmd_k";"rmd_kp"].
Example rb_checked:itrk[]YeVG[]rb_env[]YasL=true /\
forallb(fun q=>match q with panLang.Store de _=>match Yi5 de with None=>true |_=>false end |StoreByte _ _=>false |_=>true end)(subs YasL)=true /\
YoO YasL=true /\keeps_key(strlit "rmd_x")(sallow(strlit "rmd_x"))YasL=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rbC_ok:forallb(fun f=>memb f rbC)(callees YasL)=true /\
forallb(fun g=>forallb(fun f=>memb f rbC)(callees(bodyof g)))rbC=true /\
forallb(fun g=>forallb nostore(subs(bodyof g)))rbC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YkST {F}(en out:state 64 F)rv(h x addr:word 64):code en=Yi ->
Ya en(strlit "hp")h ->FLOOKUP(globals en)(strlit "rmd_x")=Some(ValWord x) ->
w2n h+40<=w2n addr ->w2n x+128<=w2n addr ->
evaluate(YasL,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr.
Proof.
intros C Hh Gx Bh Bx E.
pose proof(w2n_lt addr)as Ha;set(H:=w2n addr).
destruct rb_checked as(A & Syn & Chk & Kw).
assert(O:okH H rb_env en).
{ intros y c p[Eq|[]]L;injection Eq as <- <-;unfold Ya in Hh;rewrite Hh in L;injection L as <-;unfold H;lia. }
assert(Oi:iok[]en)by(intros y lo hi[]).
assert(Cl:forallb(entry_ok(strlit "rmd_x")(sallow(strlit "rmd_x")))(functions guestAst)=true)
by exact(YFC _ 128(or_intror(or_intror(or_intror(or_introl eq_refl))))).
assert(HG:forall p(y:state 64 F),lreach YasL en p y ->okG H YeVG y).
{ intros p y Ry g c p0[Eq|[]]L;injection Eq as <- <-.
rewrite(proj2(Yam _ _ Cl YasL en p y C Kw(Yac _ _ _ _ Ry)))in L;rewrite Gx in L;injection L as <-;unfold H;lia. }
assert(RK:forall p(y:state 64 F),lreach YasL en p y ->rok[]y)by(intros p y _ a b wa wb[]).
assert(So:sok[]en)by(intros y sh G;discriminate G).
destruct rbC_ok as(A1 & A2 & A3).
assert(Split:forall q0(u:state 64 F),reached YasL en q0 u ->lreach YasL en q0 u \/exists g,In g rbC /\In q0(subs(bodyof g))).
{ intros q0 u Ru;exact(YaDn YasL en rbC C
(fun f I=>YqT f rbC(proj1(forallb_forall _ _)A1 f I))
(fun g f Ig If=>YqT f rbC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))q0 u Ru). }
assert(Lay:YeI YasL en addr).
{ split.
- intros de dv0 s dst v Rs D V;destruct(Split _ _ Rs)as[L|(g & Ig & Iq)].
+ pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;cbn in K.
destruct(Yi5 de)eqn:Ko;[discriminate K|].
pose proof(YeCq[]YeVG H YasL en ltac:(unfold H;change(dimword 64)with 18446744073709551616 in Ha|-*;lia)HG RK[]rb_env[]de dv0 s dst v A O Oi So L Ko D V)as Bd.
apply YWe;unfold H in Bd;lia.
+ exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
- intros de dv0 s dst Rs D;exfalso;destruct(Split _ _ Rs)as[L|(g & Ig & Iq)].
+ pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;discriminate K.
+ pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS. }
exact(YgH YasL en addr C Lay(YasL,en)(reached_root _ _)Chk _ out E).
Qed.
End QcXf.

Module QcET.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import QU QaY QbN Qdf Qa0.

Open Scope N_scope.
Local Opaque evaluate.

Definition Ydyu f(args:list(exp 64)):prog 64:=
Seq(Call(Some(None,None))f args)
(Assign Local(strlit "i")(increment(strlit "i")(n2w 64))).

Definition Yf5K length_key f args:prog 64:=
While(Cmp NotLower(Var Local length_key)(increment(strlit "i")(n2w 64)))
(Ydyu f args).

 
Local Lemma Yi0m j:
w2n(n2w(j*64):word 64)+64<=dimword 64.
Proof.
rewrite w2n_n2w.
change((j*64)mod(288230376151711744*64)+64<=18446744073709551616).
rewrite N.Div0.mul_mod_distr_r.
pose proof(N.mod_lt j 288230376151711744 ltac:(discriminate));lia.
Qed.

Local Lemma Yi0H {F}(s:state 64 F)length_key len block:
Ya s length_key len ->Ya s(strlit "i")(n2w(block*64)) ->
dimword 64<=w2n len+64 ->
eval s(Cmp asm.NotLower(Var Local length_key)(increment(strlit "i")(n2w 64)))=Some(ValWord(n2w 1)).
Proof.
intros Len Cursor Big.
cbn[eval];rewrite(Ybc _ _ _ _ Cursor),Len,word_add_n2w.
replace(block*64+64)with((block+1)*64)by lia.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n.
pose proof(Yi0m(block+1))as CursorRange.
destruct(N.ltb_spec(w2n len) (w2n(n2w((block+1)*64):word 64)));[lia|reflexivity].
Qed.

Local Lemma Yi0F {F}(s t:state 64 F)length_key f args len block:
length_key<>strlit "i" ->Ya s length_key len ->Ya s(strlit "i")(n2w(block*64)) ->
evaluate(Ydyu f args,s)=(None,t) ->
Ya t length_key len /\Ya t(strlit "i")(n2w((block+1)*64)).
Proof.
intros Distinct Len Cursor Run.
destruct(Ya3 _ _ _ _ Run)as(mid & Compression & Advance).
pose proof(Yhv _ _ _ _ Compression)as Keep.
assert(AtCursor:Ya mid(strlit "i")(n2w(block*64))).
{ unfold Ya in *;rewrite Keep;exact Cursor. }
destruct(YcU _ _ _ _ Advance)as(index & Add & ->).
rewrite(Ybc mid _ _ _ AtCursor),word_add_n2w in Add.
injection Add as <-.
replace(block*64+64)with((block+1)*64)by lia.
split;[|reflexivity].
unfold Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keep;destruct(decide _);congruence.
Qed.

Theorem Ye1S {F}(s t:state 64 F)length_key f args len block:
length_key<>strlit "i" ->Ya s length_key len ->Ya s(strlit "i")(n2w(block*64)) ->
evaluate(Yf5K length_key f args,s)=(None,t) ->w2n len+64<dimword 64.
Proof.
intros Distinct Len Cursor Run.
destruct(N.lt_ge_cases(w2n len+64) (dimword 64))as[Bound|Big];[exact Bound|exfalso].
remember(clock s)as fuel eqn:Rank;revert s Rank block Len Cursor Run.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros entry -> j Nw Iw Exit.
unfold Yf5K in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite(Yi0H entry length_key len j Nw Iw Big)in Exit;cbn[ValWord]in Exit.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Exit.
destruct(clock entry=?0)eqn:Tick in Exit;[discriminate Exit|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Exit.
destruct(evaluate((Ydyu f args),dec_clock entry))as[[flow|]next]eqn:Step in Exit.
- pose proof(YfQ(Ydyu f args)eq_refl _ _ _ Step)as Bad.
destruct flow;try discriminate Exit;contradiction.
- assert(Smaller:clock next<clock entry).
{ pose proof(evaluate_clock _ _ _ _ Step);cbn[clock dec_clock set_clock]in *;lia. }
destruct(Yi0F(dec_clock entry)next length_key f args len j Distinct Nw Iw Step)
as(NextLength & NextCursor).
exact(IH(clock next)Smaller next eq_refl(j+1)NextLength NextCursor Exit).
Qed.
End QcET.

Module QGH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QcXf QaPK Qc2 QU Qa0 QxL QaB QaX QaY Qav Qdf Qnv QbN QdB Qbc Qne Qfk QgM QCY QZ Qah Qpj Qee.
Import QcET.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition rg k:exp 64:=Var Global(strlit k).
Definition Ye2x:=Seq(discard "ripemd160_block"[rg "rmd_h";Op asm.Add[loc "p";loc "i"]])(Assign Local(strlit "i")(increment(strlit "i")(n2w 64))).
Definition Yb9w:=While(Cmp asm.NotLower(loc "n")(increment(strlit "i")(n2w 64)))Ye2x.
Definition Yc6V:=Seq(discard "st_le32"[Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]];panLang.Load One(Op asm.Add[rg "rmd_h";Panop Mul[loc "i";Const(n2w 8)]])])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition Ybx6:=While(Cmp asm.Less(loc "i")(Const(n2w 5)))Yc6V.
Definition Ybkf src:=discard "ripemd160_block"[rg "rmd_h";src].
Definition Yc6U:=Seq(discard "st_le64"[Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)];panLang.Shift ast.Lsl(loc "n")(Const(n2w 3))])
(Seq(Ybkf(rg "rmd_pad"))(Seq(If(Cmp asm.Equal(loc "total")(Const(n2w 128)))(Ybkf(Op asm.Add[rg "rmd_pad";Const(n2w 64)]))panLang.Skip)
(Seq(Assign Local(strlit "i")(Const(n2w 0)))(Seq Ybx6(panLang.Return(Const(n2w 0))))))).
Definition Ye2y:=Seq(discard "memzero"[rg "rmd_pad";Const(n2w 128)])(Seq(discard "memcpy"[rg "rmd_pad";Op asm.Add[loc "p";loc "i"];loc "rem"])
(Seq(StoreByte(Op asm.Add[rg "rmd_pad";loc "rem"])(Const(n2w 128)))
(Dec(strlit "total")One(Const(n2w 64))(Seq(If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))(Assign Local(strlit "total")(Const(n2w 128)))panLang.Skip)Yc6U)))).
Definition Ye2w:=Dec(strlit "i")One(Const(n2w 0))(Seq Yb9w(Dec(strlit "rem")One(Op asm.Sub[loc "n";loc "i"])Ye2y)).
Example rmd_shape:exists c0 c1 c2 c3 c4,Yh guestFn_ripemd160=Seq(Store(rg "rmd_h")(Const c0))(Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 8)])(Const c1))
(Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 16)])(Const c2))(Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 24)])(Const c3))
(Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 32)])(Const c4))Ye2w)))).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.

Definition YCV {F}(s:state 64 F)(h x pad:word 64):=
FLOOKUP(globals s)(strlit "rmd_h")=Some(ValWord h) /\FLOOKUP(globals s)(strlit "rmd_x")=Some(ValWord x) /\FLOOKUP(globals s)(strlit "rmd_pad")=Some(ValWord pad).
Definition keeps3(p:prog 64):bool:=keeps_key(strlit "rmd_h")(sallow(strlit "rmd_h"))p &&keeps_key(strlit "rmd_x")(sallow(strlit "rmd_x"))p &&
keeps_key(strlit "rmd_pad")(sallow(strlit "rmd_pad"))p.
Lemma keep3 {F} p(s t:state 64 F)r h x pad:code s=Yi ->keeps3 p=true ->evaluate(p,s)=(r,t) ->YCV s h x pad ->YCV t h x pad.
Proof.
intros C K E(Gh & Gx & Gp);unfold keeps3 in K;repeat rewrite andb_true_iff in K;destruct K as((Kh & Kx) & Kp).
split;[|split].
- rewrite(Yao _ _(YFC _ 40(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))))(p,s)C Kh r t E);exact Gh.
- rewrite(Yao _ _(YFC _ 128(or_intror(or_intror(or_intror(or_introl eq_refl)))))(p,s)C Kx r t E);exact Gx.
- rewrite(Yao _ _(YFC _ 128(or_intror(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))))(p,s)C Kp r t E);exact Gp.
Qed.
Lemma Ybf3 {F}(s t:state 64 F)e c rest ret p B:code s=Yi ->eval s e=Some(ValWord p) ->w2n p+8<=B ->
evaluate(Seq(panLang.Store e(Const c))rest,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(rest,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\globals u=globals s /\code u=Yi /\
forall a,B<=w2n a ->memory u a=memory s a.
Proof.
intros C Ev Fit E;destruct(YaB(panLang.Store e(Const c))rest s t ret eq_refl E)as(u & St & R).
destruct(YdZ4 s u e(Const c)p St Ev ltac:(intros v V;cbn[eval]in V;injection V as <-;eauto))as(G & L & Cu & w & _ & _ & Other).
exists u;split;[exact R|split;[exact L|split;[exact G|split;[rewrite Cu;exact C|]]]].
intros a Ba;apply Other;intro Q;subst a;lia.
Qed.
Lemma YbBT {F}(s:state 64 F)g h c:eval s g=Some(ValWord h) ->eval s(Op asm.Add[g;Const c])=Some(ValWord(h+c)%w).
Proof. intro G;cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(h+(c+n2w 0))%w)=Some(ValWord(h+c)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Example rb_decl:FLOOKUP Yi(strlit "ripemd160_block")=Some([(strlit "hp",One);(strlit "blk",One)],(YasL,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yc6T {F}(s t:state 64 F)src h x:
code s=Yi ->FLOOKUP(globals s)(strlit "rmd_h")=Some(ValWord h) ->FLOOKUP(globals s)(strlit "rmd_x")=Some(ValWord x) ->
evaluate(Ybkf src,s)=(None,t) ->
locals t=locals s /\forall a:word 64,w2n h+40<=w2n a ->w2n x+128<=w2n a ->memory t a=memory s a.
Proof.
intros C Ph Px Run;split;[exact(Yhv _ _ _ _ Run)|].
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
cbn[extra.OPT_MMAP eval rg]in Args;rewrite Ph in Args;destruct(eval s src)as[w|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,rb_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros a Bh Bx.
lazymatch type of B with evaluate(_,?en)=_=>exact(YkST en z val h x a C eq_refl Px Bh Bx B)end.
Qed.
Lemma YkSZ {F}(s:state 64 F)n i:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
eval s(Cmp asm.NotLower(loc "n")(increment(strlit "i")(n2w 64)))=Some(ValWord(if i+64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;cbn[eval loc];rewrite(Ybc _ _ _ _ I),N,word_add_n2w.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+64)),(N.leb_spec(i+64)n);try lia;reflexivity.
Qed.
Theorem YgXL {F}(s t:state 64 F)h x pad n i:
code s=Yi ->YCV s h x pad ->
Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
evaluate(Yb9w,s)=(None,t) ->
exists j,Ya t(strlit "i")(n2w j) /\j<=n /\n-j<64 /\YCV t h x pad /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\(forall a:word 64,w2n h+40<=w2n a ->w2n x+128<=w2n a ->memory t a=memory s a).
Proof.
remember(n-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i -> C RG N I Le Bound E;unfold Yb9w in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YkSZ s n i N I Le Bound)in E.
destruct(N.leb_spec(i+64)n)as[More|Done].
2:{ injection E as <-;exists i;split;[exact I|split;[exact Le|split;[lia|split;[exact RG|split;[auto|intros a _ _;reflexivity]]]]]. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye2x,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfQ Ye2x eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya3 _ _ _ _ Row)as(v & Call & Inc).
destruct RG as(Gh & Gx & Gp).
destruct(Yc6T(dec_clock s)v _ h x C Gh Gx Call)as(L & W).
assert(RGv:YCV v h x pad)by exact(keep3(Ybkf(Op asm.Add[loc "p";loc "i"]))(dec_clock s)v None h x pad C ltac:(vm_compute;reflexivity)Call(conj Gh(conj Gx Gp))).
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcU _ _ _ _ Inc)as(y & Add & ->);rewrite(Ybc _ _ _ _ Iv),word_add_n2w in Add;injection Add as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+64)))v)in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k)by(intros k K;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence || reflexivity).
assert(Iz:Ya next(strlit "i")(n2w(i+64)))by reflexivity.
destruct(IH(n-(i+64))ltac:(lia)next(i+64)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)RGv
ltac:(unfold Ya;rewrite Names by discriminate;exact N)Iz More Bound E)as(j & J & B & R & Gt & Keys & Wt).
exists j;split;[exact J|split;[exact B|split;[exact R|split;[exact Gt|split]]]].
- intros k K;exact(eq_trans(Keys k K)(Names k K)).
- intros a Bh Bx;exact(eq_trans(Wt a Bh Bx)(W a Bh Bx)).
Qed.
Lemma Yg8B i j:i<9223372036854775808 ->j<9223372036854775808 ->word_lt(n2w i:word 64)(n2w j)=(i<?j).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 j);[lia|].
destruct(N.ltb_spec i j);[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Theorem YkS1 {F}(s t:state 64 F)o i:
code s=Yi ->Ya s(strlit "out")o ->Ya s(strlit "i")(n2w i) ->i<=5 ->w2n o+20<=dimword 64 ->
evaluate(Ybx6,s)=(None,t) ->forall a:word 64,w2n o+20<=w2n a ->memory t a=memory s a.
Proof.
remember(5-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i -> C O I Le Fit E.
assert(G:eval s(Cmp asm.Less(loc "i")(Const(n2w 5)))=Some(ValWord(if i<?5 then n2w 1 else n2w 0))).
{ cbn[eval loc];unfold Ya in I;rewrite I;cbn[asm.word_cmp ValWord];rewrite Yg8B by lia;destruct(i<?5);reflexivity. }
unfold Ybx6 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(N.ltb_spec i 5)as[More|Done].
2:{ injection E as <-;intros a _;reflexivity. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc6V,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfQ Yc6V eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya3 _ _ _ _ Row)as(v & Call & Inc).
assert(D:eval s(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w)).
{ unfold Ya in O,I;cbn[eval loc extra.OPT_MMAP];rewrite O,I;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(W4:w2n(o+(n2w i*n2w 4))%w=w2n o+4*i).
{ assert(Mi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd;rewrite YVo;rewrite ?Mi;change(w2n(n2w 4:word 64))with 4;try lia. }
destruct(Ycai _ _ _ _ _ little_word_decl ltac:(discriminate)Ye9O F(dec_clock s)v _ _ _ C(D:eval(dec_clock s)(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w))ltac:(rewrite W4;lia)Call)as(L & Wv).
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcU _ _ _ _ Inc)as(y & Add & ->);rewrite(Ybc _ _ _ _ Iv),word_add_n2w in Add;injection Add as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))v)in *.
assert(On:Ya next(strlit "out")o)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _)as[Q|_];[discriminate Q|exact O]).
pose proof(IH(5-(i+1))ltac:(lia)next(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)On eq_refl ltac:(lia)Fit E)as Wt.
intros a Ba;change(memory t a=memory s a);rewrite(Wt a Ba);change(memory v a=memory(dec_clock s)a);apply Wv;rewrite W4;lia.
Qed.
Definition Ye2v(a h x pad o:word 64):=w2n h+40<=w2n a /\w2n x+128<=w2n a /\w2n pad+128<=w2n a /\w2n o+20<=w2n a.
Example st64_decl:FLOOKUP Yi(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le64,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkSX {F}(s t:state 64 F)h x pad o total ret:
code s=Yi ->YCV s h x pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")o ->
(total=64 \/total=128) ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(Yc6U,s)=(Some(panSem.Return ret),t) ->forall a,Ye2v a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Tot O Size PadFit OutFit Run a(Ah & Ax & Ap & Ao).
pose proof RG as(Gh & Gx & Gp).
destruct(YaB(discard "st_le64" _)_ s t ret eq_refl Run)as(u & St & R).
assert(D:eval s(Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)])=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold Ya in Tot;cbn[eval extra.OPT_MMAP loc rg];rewrite Gp,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yq;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(Ycai _ _ _ _ _ st64_decl ltac:(discriminate)YdYJ F s u _ _ _ C D ltac:(rewrite P;lia)St)as(Lu & Wu).
assert(RGu:YCV u h x pad)by exact(keep3(discard "st_le64"[Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)];panLang.Shift ast.Lsl(loc "n")(Const(n2w 3))])
s u None h x pad C ltac:(vm_compute;reflexivity)St RG).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ St);exact C).
destruct(YaB(Ybkf(rg "rmd_pad"))_ u t ret eq_refl R)as(v & First & More).
destruct(Yc6T u v _ h x Cu(proj1 RGu)(proj1(proj2 RGu))First)as(Lv & Wv).
assert(RGv:YCV v h x pad)by exact(keep3(Ybkf(rg "rmd_pad"))u v None h x pad Cu ltac:(vm_compute;reflexivity)First RGu).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
destruct(YaB(If(Cmp asm.Equal(loc "total")(Const(n2w 128)))(Ybkf(Op asm.Add[rg "rmd_pad";Const(n2w 64)]))panLang.Skip)_ v t ret eq_refl More)
as(z & Second & Tail).
assert(SF:locals z=locals v /\code z=Yi /\memory z a=memory v a).
{ destruct(YpI _ _ _ _ Second)as[(w & _ & _ & Call)| ->];[|split;[reflexivity|split;[exact Cv|reflexivity]]].
destruct(Yc6T v z _ h x Cv(proj1 RGv)(proj1(proj2 RGv))Call)as(Lz & Wz).
split;[exact Lz|split;[rewrite(evaluate_code_invariant _ _ _ _ Call);exact Cv|exact(Wz a Ah Ax)]]. }
destruct SF as(Lz & Cz & Wz).
destruct(YaB(Assign Local(strlit "i")(Const(n2w 0)))_ z t ret eq_refl Tail)as(y & As & Tail2).
destruct(YcU _ _ _ _ As)as(val & Ev & ->);cbn[eval]in Ev;injection Ev as <-.
destruct(Qav.Ydl Ybx6 _ _ t ret(fun x0 y0 v0 X=>YfQ Ybx6 eq_refl x0 y0 _ X)Tail2)as(w & Out & Ret).
assert(Oy:Ya(set_var(strlit "i")(ValWord(n2w 0))z)(strlit "out")o).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Lz,Lv,Lu;exact O. }
pose proof(YkS1(set_var(strlit "i")(ValWord(n2w 0))z)w o 0 Cz Oy eq_refl ltac:(lia)OutFit Out a Ao)as Ww.
rewrite(YoG _ _ _ Ret);change(memory w a=memory s a);rewrite Ww;change(memory z a=memory s a);rewrite Wz,(Wv a Ah Ax).
apply Wu;rewrite P;lia.
Qed.
Lemma YkS5 {F}(s t:state 64 F)h x pad o r ret:
code s=Yi ->YCV s h x pad ->Ya s(strlit "rem")(n2w r) ->r<64 ->Ya s(strlit "out")o ->
w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(Ye2y,s)=(Some(panSem.Return ret),t) ->forall a,Ye2v a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Rem Small O PadFit OutFit E a Ab.
pose proof RG as(Gh & Gx & Gp).
destruct(YaB(discard "memzero" _)_ s t ret eq_refl E)as(u & Zero & R).
destruct(YNX s u(rg "rmd_pad")(Const(n2w 128))pad 128 C Gp eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu & Gu & Wu).
set(copy:=discard "memcpy"[rg "rmd_pad";Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaB copy _ u t ret eq_refl R)as(v & Copy & R2).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact C).
assert(RGu:YCV u h x pad)by(unfold YCV;rewrite Gu;exact RG).
assert(Pu:eval u(rg "rmd_pad")=Some(ValWord pad))by exact(proj2(proj2 RGu)).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w r)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w r)));rewrite Lu;exact Rem).
pose proof(Qee.copy_call_range u v(rg "rmd_pad")(Op asm.Add[loc "p";loc "i"])(loc "rem")pad r Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(RGv:YCV v h x pad)by exact(keep3 copy u v None h x pad Cu ltac:(vm_compute;reflexivity)Copy RGu).
pose proof(Yhv _ _ _ _ Copy)as Lv.
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
destruct(Y9I _ _ _ _ _ _ R2)as(z & Tag & R3).
assert(TagAddr:eval v(Op asm.Add[rg "rmd_pad";loc "rem"])=Some(ValWord(pad+n2w r)%w)).
{ cbn[eval extra.OPT_MMAP rg loc];rewrite(proj2(proj2 RGv));change(FLOOKUP(locals v)(strlit "rem"))with(FLOOKUP(locals v)(strlit "rem"));rewrite Lv,Lu,Rem.
change(Some(ValWord(pad+(n2w r+n2w 0))%w)=Some(ValWord(pad+n2w r)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w r)%w=w2n pad+r)by(apply Yq;lia).
destruct(YDQ _(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz & Gz & Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value & fin & [= <-] & R4 & ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaB(If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))(Assign Local(strlit "total")(Const(n2w 128)))panLang.Skip)Yc6U head fin ret eq_refl R4)as(q & Test & End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z /\memory q=memory z /\Ya q(strlit "out")o).
{ destruct(YpI _ _ _ _ Test)as[(w & _ & _ & A)| ->].
- destruct(YcU _ _ _ _ A)as(y & [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total & Sz & Tq & Gq & Mq & Oq).
assert(Cq:code q=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Tag);exact Cv).
assert(RGq:YCV q h x pad)by(unfold YCV;rewrite Gq,Gz;exact RGv).
pose proof(YkSX q fin h x pad o total ret Cq RGq Tq Oq Sz PadFit OutFit End a Ab)as Wf.
destruct Ab as(_ & _ & Ap & _).
change(memory fin a=memory s a);rewrite Wf,Mq.
rewrite Wz by lia;rewrite Wv by lia;apply Wu;lia.
Qed.
Theorem YkSA {F}(s t:state 64 F)h x pad o n ret:
code s=Yi ->YCV s h x pad ->Ya s(strlit "out")o ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->
w2n h+40<=dimword 64 ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->
evaluate(Yh guestFn_ripemd160,s)=(Some(panSem.Return ret),t) ->forall a,Ye2v a h x pad o ->memory t a=memory s a.
Proof.
intros C RG O N Width HFit PadFit OutFit E a Ab.
pose proof RG as(Gh & Gx & Gp).
destruct rmd_shape as(c0 & c1 & c2 & c3 & c4 & Sh);rewrite Sh in E.
pose proof Ab as(Ah & _ & _ & _).
assert(Wk:forall k,k+8<=40 ->w2n(h+n2w k)%w=w2n h+k)by(intros k K;apply Yq;lia).
destruct(Ybf3 s _(rg "rmd_h")_ _ _ h(w2n h+40)C(Gh:eval s(rg "rmd_h")=Some(ValWord h))ltac:(lia)E)as(u1 & E1 & L1 & G1 & C1 & W1).
destruct(Ybf3 u1 _ _ _ _ _ _(w2n h+40)C1(YbBT u1(rg "rmd_h")h(n2w 8)ltac:(change(FLOOKUP(globals u1)(strlit "rmd_h")=Some(ValWord h));rewrite G1;exact Gh))
ltac:(rewrite(Wk 8)by lia;lia)E1)as(u2 & E2 & L2 & G2 & C2 & W2).
destruct(Ybf3 u2 _ _ _ _ _ _(w2n h+40)C2(YbBT u2(rg "rmd_h")h(n2w 16)ltac:(change(FLOOKUP(globals u2)(strlit "rmd_h")=Some(ValWord h));rewrite G2,G1;exact Gh))
ltac:(rewrite(Wk 16)by lia;lia)E2)as(u3 & E3 & L3 & G3 & C3 & W3).
destruct(Ybf3 u3 _ _ _ _ _ _(w2n h+40)C3(YbBT u3(rg "rmd_h")h(n2w 24)ltac:(change(FLOOKUP(globals u3)(strlit "rmd_h")=Some(ValWord h));rewrite G3,G2,G1;exact Gh))
ltac:(rewrite(Wk 24)by lia;lia)E3)as(u4 & E4 & L4 & G4 & C4 & W4).
destruct(Ybf3 u4 _ _ _ _ _ _(w2n h+40)C4(YbBT u4(rg "rmd_h")h(n2w 32)ltac:(change(FLOOKUP(globals u4)(strlit "rmd_h")=Some(ValWord h));rewrite G4,G3,G2,G1;exact Gh))
ltac:(rewrite(Wk 32)by lia;lia)E4)as(u5 & E5 & L5 & G5 & C5 & W5).
assert(RG5:YCV u5 h x pad)by(unfold YCV;rewrite G5,G4,G3,G2,G1;exact RG).
assert(Lk:forall k,FLOOKUP(locals u5)k=FLOOKUP(locals s)k)by(intro k;rewrite L5,L4,L3,L2,L1;reflexivity).
assert(M5:memory u5 a=memory s a)by(rewrite W5,W4,W3,W2,W1 by lia;reflexivity).
unfold Ye2w in E5.
destruct(returned_decl _ _ _ _ _ _ _ E5)as(v0 & fin & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qav.Ydl Yb9w _ head fin ret(fun x0 y v X=>YfQ Yb9w eq_refl x0 y _ X)Phase)as(z & Blocks & After).
assert(Nh:Ya head(strlit "n")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact N).
pose proof(Ye1S head z(strlit "n")(strlit "ripemd160_block")
[rg "rmd_h";Op asm.Add[loc "p";loc "i"]](n2w n)0 ltac:(discriminate)Nh eq_refl Blocks)as Small.
rewrite w2n_n2w,N.mod_small in Small by exact Width.
destruct(YgXL head z h x pad n 0 C5 RG5 Nh eq_refl ltac:(lia)Small Blocks)as(j & Iz & Le & R & RGz & Keys & Wz).
assert(Nz:Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact Nh).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value & last & V & Body & ->).
unfold Ya in Iz,Nz;cbn[eval extra.OPT_MMAP loc]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;
rewrite <-n2w_sub in V by lia;injection V as <-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Ob:Ya b(strlit "out")o).
{ unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact O. }
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Blocks);exact C5).
pose proof(YkS5 b last h x pad o(n-j)ret Cz RGz eq_refl R Ob PadFit OutFit Body a Ab)as Wt.
destruct Ab as(_ & Ax & _ & _).
change(memory last a=memory s a);rewrite Wt;change(memory z a=memory s a);rewrite Wz by lia;exact M5.
Qed.
End QGH.

Module QHJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbK QGH QJ QG.

Theorem Ybi7 input ctxt initial k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)p s ->
exists h x pad,YCV s h x pad.
Proof.
intros Decls Visit.
assert(Installed:forall key,declared_word key false guestAst=true ->Yhq s key).
{ intros key Check;apply(Yqg _ _ _ _ key Visit).
change(Yhq initial key).
eapply(YZA key guestAst _ initial false);[discriminate|exact Decls|exact Check]. }
destruct(Installed(strlit "rmd_h")ltac:(vm_compute;reflexivity))as(h & H).
destruct(Installed(strlit "rmd_x")ltac:(vm_compute;reflexivity))as(x & X).
destruct(Installed(strlit "rmd_pad")ltac:(vm_compute;reflexivity))as(pad & Pad).
exists h,x,pad;exact(conj H(conj X Pad)).
Qed.
End QHJ.

Module Qb9o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QcET Qbk4 Qcgs QD7 QcUw QT QU Qa0 Qav QaX Qdf QaB.

Open Scope N_scope.
Local Opaque evaluate.

Theorem YgW4 {F}(s t:state 64 F)len ret:
Ya s(strlit "len")len ->
evaluate(Yh guestFn_sha256,s)=(Some(panSem.Return ret),t) ->
w2n len+64<dimword 64.
Proof.
intros Len Run.
destruct(YaB Ye7p _ s t ret eq_refl Run)as(u & Init & Rest).
pose proof(Yhv _ _ _ _ Init)as CallerLocals.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(value & done & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qav.Ydl YbkY _ head done ret
(fun x y v E=>YfQ YbkY eq_refl x y _ E)Phase)as(end_blocks & Blocks & _).
assert(LenAtHead:Ya head(strlit "len")len).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,CallerLocals;exact Len. }
exact(Ye1S head end_blocks(strlit "len") (strlit "sha256_block")
[Var Global(strlit "sha_st");YEy]len 0 ltac:(discriminate)LenAtHead eq_refl Blocks).
Qed.
End Qb9o.

Module ShaEffect.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qua Qx4 QxL Qbk4 Qan QtW Qab Qx7 QQ Qb9o.
Local Opaque Yi guestAst evaluate dispatcher.
 
Example sha_below_scratch:w2n YNx+64<=scratchStart /\w2n YPS+128<=scratchStart.
Proof. vm_compute;split;discriminate. Qed.
Example sha_keys:forallb(fun r=>keeps_key(strlit "sha_st")(sallow(strlit "sha_pad"))(bodyof r) &&keeps_key(strlit "sha_pad")(sallow(strlit "sha_pad"))(bodyof r))closed3=true /\
forallb(entry_ok(strlit "sha_st")(sallow(strlit "sha_pad")))(functions guestAst)=true /\
forallb(entry_ok(strlit "sha_pad")(sallow(strlit "sha_pad")))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sha_params:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_sha256,One)).
Proof. vm_compute;reflexivity. Qed.
Section ShaEffect.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed3.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Hypothesis Mst:mapped start.
 
Hypothesis ShaStart:YIS start YNx YPS.
Theorem Ycit b0 e0 p(s:state 64 F)args bd ls rt ret(t:state 64 F):
act isW3(bodyof r)start b0 e0 p s ->YJ p(strlit "sha256")args ->QJ.entry_call s(strlit "sha256")args bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,H<=w2n a ->memory t a=memory s a.
Proof.
intros A Here En Run.
pose proof(Yjv isW3 _ _ _ _ _ _ A)as Rp.
pose proof(YN _ _ C _ _ Rp)as Cs.
pose proof(entry_sok _ _ _ _ _ _ Cs En)as So.
destruct(YbEg r H start Ir C Hd HS HAall Start _ _ _ _ _ _ A Here eq_refl)as(rs & Req & Rooms).
destruct sha_keys as(K & Cl1 & Cl2);rewrite forallb_forall in K;pose proof(K r Ir)as Kr;apply andb_true_iff in Kr as(K1 & K2).
pose proof(proj2(Yam _ _ Cl1 _ start _ _ C K1 Rp))as G1.
pose proof(proj2(Yam _ _ Cl2 _ start _ _ C K2 Rp))as G2.
destruct En as(vs & Args & L & Cl).
destruct args as[|src[|len[|dst[|x rest]]]];cbn in Req;try discriminate Req.
injection Req as <-.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s src)as[vsrc|]eqn:Es;[|discriminate Args].
destruct(eval s len)as[vlen|]eqn:El;[|discriminate Args].
destruct(eval s dst)as[vdst|]eqn:Ed;[|discriminate Args].
injection Args as <-.
rewrite Cs in L;destruct(Y8x _ _ _ _ sha_params _ _ _ _ L)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Lk:FLOOKUP(locals en)(strlit "len")=Some vlen /\FLOOKUP(locals en)(strlit "out")=Some vdst).
{ unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Lk as(Llen & Lout).
assert(Word1:forall x v,sget(params(strlit "sha256"))x=Some One ->FLOOKUP(locals en)x=Some v ->exists w,v=ValWord w).
{ intros x v G Lx;destruct(So x One G)as(v' & Lx' & Sh);rewrite Lx in Lx';injection Lx' as <-.
destruct v as[[w]|vs'|nm fs];[exists w;reflexivity|cbn in Sh;discriminate Sh|cbn in Sh;discriminate Sh]. }
destruct(Word1(strlit "len")vlen ltac:(vm_compute;reflexivity)Llen)as(wl & ->).
destruct(Word1(strlit "out")vdst ltac:(vm_compute;reflexivity)Lout)as(o & ->).
pose proof(Rooms dst 32 o(or_introl eq_refl)Ed)as Ro.
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ Mst Rp).
assert(Men:mapped en)by(destruct Ms as(Cm & Dm);split;[exact Cm|exact Dm]).
assert(Gen:YIS en YNx YPS).
{ destruct ShaStart as(S1 & S2);split;[change(FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord YNx));rewrite G1;exact S1|
change(FLOOKUP(globals s)(strlit "sha_pad")=Some(ValWord YPS));rewrite G2;exact S2]. }
assert(Hl:Ya en(strlit "len")(n2w(w2n wl)))by(unfold Ya;rewrite n2w_w2n;exact Llen).
assert(ActualLen:Ya en(strlit "len")wl)by exact Llen.
pose proof(YgW4 en t wl ret ActualLen Run)as LB.
destruct sha_below_scratch as(Bs & Bp).
destruct(Ye7i en t YNx YPS o(w2n wl)ret Men Gen Lout Hl LB ltac:(lia)ltac:(lia)ltac:(lia)Run)as(Gt & Mt).
split;[exact Gt|].
intros a Ha;change(memory s a)with(memory en a);apply Mt.
split;[|split];right;lia.
Qed.
End ShaEffect.
End ShaEffect.

Module RmdEffect.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qua QGH ShaEffect QtW Qab Qx7 QQ.
Local Opaque Yi guestAst evaluate dispatcher.
 
Example rmd_params:FLOOKUP Yi(strlit "ripemd160")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_ripemd160,One)).
Proof. vm_compute;reflexivity. Qed.
Section RmdEffect.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed3.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Hypothesis Mst:mapped start.
 
Hypothesis RmdStart:exists h x pad,YCV start h x pad.
Theorem Ycis b0 e0 p(s:state 64 F)args bd ls rt ret(t:state 64 F):
act isW3(bodyof r)start b0 e0 p s ->YJ p(strlit "ripemd160")args ->QJ.entry_call s(strlit "ripemd160")args bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->forall a,H<=w2n a ->memory t a=memory s a.
Proof.
intros A Here En Run.
pose proof(Yjv isW3 _ _ _ _ _ _ A)as Rp.
pose proof(YN _ _ C _ _ Rp)as Cs.
pose proof(entry_sok _ _ _ _ _ _ Cs En)as So.
destruct(YbEg r H start Ir C Hd HS HAall Start _ _ _ _ _ _ A Here eq_refl)as(rs & Req & Rooms).
pose proof(okG_reached H(bodyof r)start C(Yefa r Ir)Start _ _ Rp)as G.
pose proof(Yefa r Ir)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(Keep:forall k c,In(k,c)statT ->FLOOKUP(globals s)k=FLOOKUP(globals start)k).
{ intros k c I;exact(proj2(Yam _ _(YFC k c I)_ start _ _ C(K(k,c)I)Rp)). }
destruct RmdStart as(h & x & pad & Gh & Gx & Gp).
assert(Sh:FLOOKUP(globals s)(strlit "rmd_h")=Some(ValWord h))by(rewrite(Keep(strlit "rmd_h")40 ltac:(cbn;tauto));exact Gh).
assert(Sx:FLOOKUP(globals s)(strlit "rmd_x")=Some(ValWord x))by(rewrite(Keep(strlit "rmd_x")128 ltac:(cbn;tauto));exact Gx).
assert(Sp:FLOOKUP(globals s)(strlit "rmd_pad")=Some(ValWord pad))by(rewrite(Keep(strlit "rmd_pad")128 ltac:(cbn;tauto));exact Gp).
pose proof(G(strlit "rmd_h")40 h ltac:(cbn;tauto)Sh)as Rh.
pose proof(G(strlit "rmd_x")128 x ltac:(cbn;tauto)Sx)as Rx.
pose proof(G(strlit "rmd_pad")128 pad ltac:(cbn;tauto)Sp)as Rpd.
destruct En as(vs & Args & L & Cl).
destruct args as[|src[|len[|dst[|x0 rest]]]];cbn in Req;try discriminate Req.
injection Req as <-.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s src)as[vsrc|]eqn:Es;[|discriminate Args].
destruct(eval s len)as[vlen|]eqn:El;[|discriminate Args].
destruct(eval s dst)as[vdst|]eqn:Ed;[|discriminate Args].
injection Args as <-.
rewrite Cs in L;destruct(Y8x _ _ _ _ rmd_params _ _ _ _ L)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Lk:FLOOKUP(locals en)(strlit "n")=Some vlen /\FLOOKUP(locals en)(strlit "out")=Some vdst).
{ unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Lk as(Llen & Lout).
assert(Word1:forall y v,sget(params(strlit "ripemd160"))y=Some One ->FLOOKUP(locals en)y=Some v ->exists w,v=ValWord w).
{ intros y v Gy Ly;destruct(So y One Gy)as(v' & Ly' & Shp);rewrite Ly in Ly';injection Ly' as <-.
destruct v as[[w]|vs'|nm fs];[exists w;reflexivity|cbn in Shp;discriminate Shp|cbn in Shp;discriminate Shp]. }
destruct(Word1(strlit "n")vlen ltac:(vm_compute;reflexivity)Llen)as(wl & ->).
destruct(Word1(strlit "out")vdst ltac:(vm_compute;reflexivity)Lout)as(o & ->).
pose proof(Rooms dst 20 o(or_introl eq_refl)Ed)as Ro.
assert(Hl:Ya en(strlit "n")(n2w(w2n wl)))by(unfold Ya;rewrite n2w_w2n;exact Llen).
assert(RGen:YCV en h x pad)by(split;[exact Sh|split;[exact Sx|exact Sp]]).
intros a Ha;change(memory s a)with(memory en a).
apply(YkSA en t h x pad o(w2n wl)ret Cs RGen Lout Hl(w2n_lt wl)ltac:(lia)ltac:(lia)ltac:(lia)Run).
split;[|split;[|split]];lia.
Qed.
End RmdEffect.
End RmdEffect.

Module QGt.
Import Base Classical.
Import words.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qnp QHp QGS Qhn Qua QHJ QGH RmdEffect ShaEffect QxL Qx4 Qan Qh7 Qpj Qcr QJ Qao QG QQ QN Qae Qad QaL QlG QbU Qaf.

Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YR4 input ctxt initial k site caller r args root ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
Yoh r=true ->YJ site r args ->QJ.entry_call caller r args root ls rt ->
let en:=set_locals ls(dec_clock caller)in
mapped en /\okG scratchStart statT en /\YIS en YNx YPS /\
(exists h x pad,YCV en h x pad) /\
(forall y sh args0 tail s,reached root en(DecCall y sh(strlit "alloc")args0 tail)s ->
exists hp,Yo s hp /\w2n hp<=scratchStart).
Proof.
intros Decls Visit Name Here Enter.
assert(Mark:YKP site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(Ybgf input ctxt initial k site caller Decls Visit Mark)
as(Map & Rooms & Sha).
pose proof(Ybi7 input ctxt initial k site caller Decls Visit)as Rmd.
pose proof(Yjdv input ctxt initial k site caller Decls Visit Mark)as Heap.
pose proof(Qcr.entry_body caller r args root ls rt(proj1 Map)Enter)as Root;subst root.
set(en:=set_locals ls(dec_clock caller)).
change(mapped en)in Map;change(okG scratchStart statT en)in Rooms.
change(YIS en YNx YPS)in Sha.
change(exists h x pad,YCV en h x pad)in Rmd.
refine(conj Map(conj Rooms(conj Sha(conj Rmd _)))).
intros y sh arguments tail s At.
destruct(Ycxp en s r(w2n YF)y sh arguments tail
Name(proj1 Map)Heap At)as(hp & Ptr & _ & Upper).
exists hp;exact(conj Ptr Upper).
Qed.

Local Lemma batch3_portable r:In r closed3 ->Yoh r=true.
Proof.
cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
End QGt.

Module Qwc.
Import QKo.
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
Import Qzo QDm Qhn Qua Qh7 QCj LinRel QAP QEh QFa QFI QlG QtL Qap QCg Qd7 QeV Qpl QGt Qvl Qzm QJ Qao Qaf QN QT QG QQ Ql1 SiteEm Qnp QU Qpj.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition modular_helpers f:=Ya4Q f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked:
YQd isWR(Qhn.bodyof mR)rS modular_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable:Yoh mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example Yql:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl:
FLOOKUP Yi(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl:
FLOOKUP Yi(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl:
FLOOKUP Yi(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet:Yeu(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl:
FLOOKUP Yi(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rS].
Local Opaque Yi.

Local Lemma evaluated_nth {A B}(f:A->option B)xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room {F}(s:state 64 F)args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
YQT scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YbwC vs j 1%Z[]len AtL),YbwD in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length {A B}(f:A->option B)xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:
code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(YNu _ _ Shape).
Qed.

Local Lemma entered_arguments_length {F}(s:state 64 F)f args body ls rt params rt0:
code s=Yi ->QJ.entry_call s f args body ls rt ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick)Decl.
rewrite(mapped_argument_length _ _ _ Args).
exact(entered_values_length s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydi s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YaCp(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof Yql;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydi s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(Ydi s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YEA s _ _ _ ls rt a Code Enter).
refine(YaW7(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof Yql;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YQT scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->YnE a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(Ydi s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcG s t(strlit "buffer_read")_ _ ls rt r
Code buffer_quiet Enter Run Flow)as(ret & ->).
pose proof Yql as Narrow.
destruct(YbbY(set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition modexp_division_room(vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition modular_division_memory_frame {F}(a:word 64):Prop:=
forall(s:state 64 F)args vs body ls rt,
code s=Yi ->
QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room vs scratchStart ->
YnE a s body ls.

Theorem Yjdi input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YJ site mR args ->
QJ.entry_call caller mR args(Qhn.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YG ev ->scratchStart<=w2n a ->
Yaon ev a ->
@modular_division_memory_frame HostMemory.HostMemory a ->
YnE a caller(Qhn.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YR4 input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof Yql;lia).
refine(Ycv2 isWR caller mR args _ ls rt ev a Code modular_portable Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart
(Qhn.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YbCy)
retsR_sound rrelR_sound).
- exact(Yciw scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yjv isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ en Code _ _ AtSite)as Cs.
pose proof(YRu isWR(Qhn.bodyof mR)en rS
modular_helpers b be p s f actual Code modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(YbWi scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(Yani s out f actual bd als art r Cs Heap Enter Run a).
+ apply YqT in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(YBm caller mR args _ ls rt ev Code modular_portable Entry Active
_ _ AtSite)as Current.
exact(Ybzu s(strlit "charge_gas")actual bd als art ev a[]Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
* exact(modular_buffer_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_copy_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_zero_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(Ycix scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Qwc.

Module QJH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qh7 QDh QGA QGD QGR QHI QHT QGz QIl QHS QId Qah QIm Qx4 Qan QxL QbY QID QIE QIM.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QzX QbU QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL.
Import QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt.
Import QeO QbF QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw.
Import QeT Qaf Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw.
Import QpI PlacedSites QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI.
Import RunInvCont Qrj QeV Qnv SiteEm Qrz QrD QrH QsP.
Import QhS QgM QqO Qax QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5.
Import QlF Qdc QrM QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy.
Import Qnx QkV CoreSites3 QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr.
Import Qcw Qbz Qa3 QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9.
Import Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB.
Import QdP Qq9 Qln Qw6 Qw9 QmX QCY Qlb QiB Qf1 Qcm.
Import QaS QGj Qbt QbJ QDI Qdg Qct QbO QG QcI Qcu QfC.
Import QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf QvL Qxk.
Import QfT QcT Qzq QfI QgF QbR QiW QCb QA8 QBp.
Import QBK Qww Qtg Qbd Qt2 QtD QeM Qan QaU Qaj.
Import QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda Qh3.
Import QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8 QCG Qai.
Import QpR Qjb QfO Qde Qfj QCl QlA QbG QBU Qfo.
Import Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh QFz.
Import QDg QFE QpY Qav Qse Qw3 QBn QhV QCi QCV QFi.
Import QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe Qks Qgg.
Import Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt QB5 Qmc.
Import QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1 QyN QAF.
Import QCP QEs QkK QEN LowCells QER QES QEt QEx QiP QbA QDY.
Import QE8 QD1 Qi9 QzB QFu Qau Qdb QeA QF8.
Import QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1 QeB Qbn.
Import QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh QE9 QC0.
Import Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym QAp QrB.
Import QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA QeU Qx8.
Import QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT Qbb QaO.
Import Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh QgL Qgu.
Import QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS Qef.
Import QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8.
Import QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM QgO Qfs.
Import QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2.
Import Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN.
Import Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3.
Import Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC.
Import Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy QaD Qbx.
Import QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE QcA Qdw.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8 QFA QuF.
Import extra.
Import finite_map alist.
Import QIN Qnp QHp Qjr QGS Qjv QoM QIF Qpj QiM QhZ Qwm.
Import Ql9 QbP QtR QnW.
Import QI2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 




Section H2Pairs.
Let stat:=hstat.
Fixpoint h2pairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with
| Seq a b=>h2pairs se env ix a ++ h2pairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>h2pairs se env ix a ++ h2pairs se env ix b
| While g b=>h2pairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>h2pairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>h2pairs((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>h2pairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>[]end
| panLang.Store de dv=>[(de,dv,match Yi5 de with Some _=>true |None=>match vsize se dv with Some n=>YNq stat env ix de(8*n) |None=>false end end)]
| StoreByte de dv=>[(de,dv,YNq stat env ix de 1)]
| _=>[]end.
End H2Pairs.












 
End QJH.

Module QDx.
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
Import QN QT QJ Qaf Qfo Qt2 QAm QpY QdF.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Definition YeYh f:=existsb(fun n=>bool_decide(f=strlit n))
["tx_encode_generic";"keccak256";"secp256k1_recover"].
Definition YeYg f:=bool_decide(f=strlit "trap_with") ||YeYh f.
Example public_recovery_writers_checked:
effect_body YawI(fun _ _=>false)(returning_tree YeYg 16)Y6i=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkjI {F}(en z:state 64 F)a rv:
code en=Yi ->YaKn Y6i en a YeYh ->
evaluate(Y6i,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros C Calls Run;assert(Front:YaKn Y6i en a YeYg).
{ intros f vs p ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[Trap|Remaining].
- apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look(Yh guestFn_trap_with).
exact(f_equal(fun m=>m a)(YcEd u t _ Body)).
- exact(Calls _ _ _ _ _ Remaining Look _ _ _ At Body). }
exact(YaGb _ en a C YawI(fun _ _=>false)
(returning_tree YeYg 16) (Yb9s _ _ en a C Front 16)
(Yb29 _ en a)ltac:(intros;discriminate)_ public_recovery_writers_checked _ _ _(reached_root _ _)Run Logic.I).
Qed.
End QDx.

Module QaC4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qag QfI Qzq QQ QHC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QH9.
Import Qx7.
Import QcgL.
Import QcgM QaM QJ Qe7 Qtm.
Import QcVy QAm QaBx QnW QaB QDR Qav Qhj Qa8 Qfk Qbl Qaa QcE Qae.
Definition mul2:=Yh guestFn_ec_mul2.
Definition YcC0:=match mul2 with Seq _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))))))=>q|_=>Skip end.
Definition loop_mark(p:prog 64):=match p with Seq(While _ _)_=>true|_=>false end.
Definition YjKw:=Seq YcYu(Seq YbBW(panLang.Return(Const(n2w 0)))).
Lemma YlqX:prefix_target loop_mark[YawU;strlit "mark"]YcC0=Some YjKw.
Proof. vm_compute;reflexivity. Qed.
Lemma YlqZ:lower_prefix loop_mark(strlit "sum")5 YcC0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlqY {F} (s t:state 64 F)sum out mark ret:
mapped s ->Ya s(strlit "sum")sum ->Ya s YawU out ->
Ya s(strlit "mark")mark -> w2n out+95<dimword 64 ->w2n sum+95<dimword 64 ->
evaluate(YcC0,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n sum ->w2n a<w2n out ->memory t a=memory s a.
Proof.
intros M Sum Out Mark Fo Fs E a S O.
destruct(YgP _ _ _ _ YlqX _ _ _ _ _(reached_root _ s)E)
as(u & last & Path & Site & Slots & End).
pose proof(YjAt _ _ _ _ _ _ _ Path YlqZ sum M Sum Fs a S)as Start.
destruct(YrI _ _ _ _ _ Path _ _ End)as(orig & Total & Same).
rewrite E in Total;injection Total as <-.
assert(Mu:mapped u)by(split;[rewrite(YlG _ _ _ _ Site);apply M|rewrite(YbN _ _ _ _ Site);apply M]).
assert(Ou:Ya u YawU out)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Out).
assert(Marku:Ya u(strlit "mark")mark)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Mark).
destruct(Ydl YcYu _ u last ret(YK8(fun _=>false) (fun _=>False)ltac:(intros x H;discriminate H)YcYu eq_refl)End)as(v & Loop & Tail).
pose proof(YjKM u v out None Mu Ou Fo Loop a O)as Mid.
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite(Ybl(strlit "mark")YcYu eq_refl _ _ _ Loop Logic.I);exact Marku).
destruct(YaB YbBW _ v last ret eq_refl Tail)as(z & Release & R).
destruct(Yc5g v z mark(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 Mu))Mv Release)as(_ & Z).
destruct(Yly z last(Const(n2w 0)) (n2w 0)ret eq_refl R)as(-> & ->).
change(Yx t)with(memory t,globals t)in Same;pose proof(f_equal(fun x=>fst x a)Same)as Final;change(memory t a=memory z a)in Final;rewrite Final;rewrite Z,Mid;exact Start.
Qed.

Theorem YjC3 {F} (s t:state 64 F)hp out ret :
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yy ->Ya s YawU out ->w2n out+95<dimword 64 ->
evaluate(Ybux(strlit "sum")96 YcC0,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n out ->w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros M Hp Hi Out Fit E a Ao Ah.
destruct(YgnA s t(strlit "sum")96 YcC0 hp ret(proj1 M)Hp Hi ltac:(discriminate)eq_refl E)
as(u & last & Run & Cu & Mark & Sum & Mu & Gu & Room & End & Slots & Gt & Mt & Du).
assert(Map:mapped u)by(split;[exact Cu|rewrite Du;apply M]).
assert(Ou:Ya u YawU out)by(unfold Ya;rewrite Slots by discriminate;exact Out).
rewrite Mt,(YlqY u last hp out hp ret Map Sum Ou Mark Fit ltac:(pose proof(w2n_lt(Yaa hp(n2w 96)));lia)Run a Ah Ao),Mu;reflexivity.
Qed.
End QaC4.

Module Qaxq.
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
Import QN QT QJ Qaf Qfo Qt2 QAm QpY QdF.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QaC4 QfI QaP QHC QcgL QcgM Qa2 ProtectedGlobal QU QQ Qat QAm Qae Qag.
Definition YcsS(p:prog 64):=forall F(s t:state 64 F)hp out ret a,
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s YawU out ->w2n out+95<dimword 64 ->w2n a<w2n hp ->w2n a<w2n out ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma YjKK: YcsS(Ybux(strlit "sum")96 YcC0).
Proof. intros F s t hp out ret a M H Hi O Fo L1 L2 E;exact(YjC3 s t hp out ret M H Hi O Fo E a L2 L1). Qed.
Lemma YjKO key sh f args body:key<>YawU ->arithmetic_function 7 f=true ->
YcsS body ->YcsS(DecCall key sh f args body).
Proof.
intros Ne Checked Continue F s t hp out ret a M H Hi O Fo L1 L2 E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & A & Look & Call & Rest & ->).
rewrite(proj1 M)in Look.
pose proof(YsA 7 f Checked _ _ _ _ Look(set_locals ls(dec_clock s))mid _(proj1 M)Call)as Data.
lazymatch type of Rest with evaluate(_,?u)=_=>set(bound:=u)in * end.
assert(Ob:Ya bound YawU out).
{ unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact O. }
assert(Hb:FLOOKUP(globals bound)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp));rewrite(f_equal snd Data:globals mid=globals s);exact H).
change(memory last a=memory s a);rewrite(Continue F bound last hp out ret a(YP _(set_locals ls(dec_clock s))_ _ Call M)Hb Hi Ob Fo L1 L2 Rest);exact(f_equal(fun g=>fst g a)Data).
Qed.
Lemma YjKN p q:YdMr YawU 7 p=true ->
QaP.framed YawU p=true ->
call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")7)p=true ->
YcsS q ->YcsS(Seq p q).
Proof.
intros Checked Local Heap Next F s t hp out ret a M H Hi O Fo L1 L2 E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]mid]eqn:Part.
- injection E as -> <-;exact(YdMs _ _ _ Checked s mid out _ M O Fo Part a L2).
- pose proof(YdMs _ _ _ Checked s mid out _ M O Fo Part a L2)as Keep.
assert(Om:Ya mid YawU out)by(unfold Ya;rewrite(Ybl _ _ Local _ _ _ Part Logic.I);exact O).
assert(Hm:FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))by(rewrite(YbD _ _(@Ybw F _ 7)_ Heap _ _ _(proj1 M)Part);exact H).
rewrite(Next F mid t hp out ret a(YP _ _ _ _ Part M)Hm Hi Om Fo L1 L2 E);exact Keep.
Qed.
Theorem YiTx:YcsS mul2.
Proof.
repeat first[apply YjKK|apply YjKN;[vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|]|
apply YjKO;[discriminate|vm_compute;reflexivity|]].
Qed.
End Qaxq.

Module QDa.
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
Import QN QT QJ Qaf Qfo Qt2 QAm QpY QdF.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Definition Ydqv f:=existsb(fun n=>bool_decide(f=strlit n))["secp256k1_decompress_r";"ec_mul2";"ec_to_affine";"u256_to_be32";"fn_mul";"trap_with"].
Example curve_writes_checked:effect_body YawI(fun _ _=>false)(returning_tree Ydqv 19)(Yh guestFn_secp256k1_recover)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcgM Qaxq QaC4 Qx7 Qla QHH QpY QQ Qab QU Qae Qaa.
Definition Y0X:=Yh guestFn_secp256k1_recover.
Definition Yik5 {F}(en:state 64 F) (a:word64):=
(forall u,reached Y0X en(Yh guestFn_secp256k1_decompress_r)u ->
exists b,Ya u(strlit "out")b /\w2n a<w2n b /\w2n b+95<dimword 64) /\
(forall u,reached Y0X en mul2 u ->exists hp b,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\
w2n hp<=w2n Yy /\Ya u(strlit "out")b /\w2n b+95<dimword 64 /\w2n a<w2n hp /\w2n a<w2n b) /\
(forall u,reached Y0X en(Yh guestFn_ec_to_affine)u ->
exists b,Ya u(strlit "pt")b /\w2n a<w2n b /\w2n b+95<dimword 64) /\
(forall u,reached Y0X en YauE u ->exists b,Ya u(strlit "out")b /\w2n a+8<=w2n b /\w2n b+32<=dimword 64).
Theorem YfLR {F}(en z:state 64 F)a rv:
mapped en ->YaKn Y0X en a(fun f=>bool_decide(f=strlit "fn_mul")) ->
Yik5 en a ->evaluate(Y0X,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Product(D & Mul & Aff & Emit)Run.
assert(Front:YaKn Y0X en a Ydqv).
{ intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold Ydqv in Ok;apply existsb_exists in Ok as(n & In & Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_secp256k1_decompress_r);destruct(D _ At)as(b & Hb & Low & Fit).
exact(YinX u t b _ Mu Hb Fit Body a Low).
- lookup_merge_table_body Look(Yh guestFn_ec_mul2);destruct(Mul _ At)as(hp & b & Hp & Hi & Out & Fit & L1 & L2).
exact(YiTx F u t hp b v a Mu Hp Hi Out Fit L1 L2 Body).
- lookup_merge_table_body Look(Yh guestFn_ec_to_affine);destruct(Aff _ At)as(b & Hb & Low & Fit).
exact(YfSx u t b _ Mu Hb Fit Body a Low).
- lookup_merge_table_body Look(Yh guestFn_u256_to_be32);destruct(Emit _ At)as(b & Hb & Low & Fit).
exact(YizM u t b v Mu Hb Fit Body a Low).
- exact(Product(strlit "fn_mul")vs p ls rt eq_refl Look _ _ _ At Body).
- lookup_merge_table_body Look(Yh guestFn_trap_with);exact(f_equal(fun m=>m a)(YcEd u t _ Body)). }
exact(YaGb _ en a(proj1 M)YawI(fun _ _=>false)
(returning_tree Ydqv 19)(Yb9s _ _ en a(proj1 M)Front 19)(Yb29 _ en a)
ltac:(intros;discriminate)_ curve_writes_checked _ _ _(reached_root _ _)Run Logic.I).
Qed.
End QDa.

Module QdoL.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Import QbBU Qjl Qab Qdx Qu6 Qaix Qrp.
Import QbML QAq Qbhr.
Local Opaque evaluate.
Import QbWF QcDi Qb8H QcU4 QcU5 QbWu.
Import QcDj Qb79 Qdf QbWv.
Definition YbmB key(g:exp 64):(N*N):=match g with
|Cmp asm.Lower(panLang.Const z)(Var Local k)=>if decide(z=n2w 0 /\k=key)then(1,16)else(0,16)
|Cmp asm.Lower(Var Local k)(Var Local bound)=>if decide(k=key /\(bound=strlit "m" \/bound=strlit "n"))then(0,15)else(0,16)
|_ =>(0,16)end.
Lemma YlL6 {F}(s:state 64 F)key m n lo hi g w:
w2n m<=16 ->w2n n<=16 ->hi<=16 ->YaAT key m n lo hi s ->
eval s g=Some(ValWord w) ->w<>n2w 0 ->
let '(l,h):=YbmB key g in YaAT key m n(N.max lo l)(N.min hi h)(dec_clock s).
Proof.
intros M N H(C & Mm & Nn & R)G Nz.
assert(Default:YaAT key m n(N.max lo 0)(N.min hi 16)(dec_clock s)).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros v V;destruct(R _ V);lia. }
unfold YbmB;destruct g;try exact Default.
destruct c;try exact Default;destruct g1;try exact Default.
- destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & ->)|];[|exact Default].
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(Ya s key a)in A;destruct(R _ A)as(L & U).
cbn[eval]in G;rewrite A in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 0:word 64))with 0 in G.
destruct(N.ltb_spec 0(w2n a));[lia|injection G as <-;contradiction].
- destruct v;try exact Default;destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & [->| ->])|];try exact Default.
all:split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(Ya s key a)in A;destruct(R _ A)as(L & U);
cbn[eval]in G;rewrite A in G;rewrite Mm in G || rewrite Nn in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;
lazymatch type of G with context[(w2n a <? ?v)%N]=>destruct(N.ltb_spec(w2n a)v)end;[lia|injection G as <-;contradiction].
Qed.

Lemma Yho9 {F} key m n l h k:
(k=strlit "m" \/k=strlit "n") ->w2n m<=16 ->w2n n<=16 ->@Ybda F key m n l h(Var Local k).
Proof. intros[-> | ->]M N s w(_ & Mm & Nn & _)E;cbn[eval]in E;rewrite Mm in E || rewrite Nn in E;injection E as <-;lia. Qed.
Lemma YlL3 {F} key m n l h k:
((k=key /\0<l /\h<=16) \/(k=strlit "m" /\1<=w2n m<=16) \/(k=strlit "n" /\1<=w2n n<=16)) ->
@Ybda F key m n l h(Op asm.Sub[Var Local k;panLang.Const(n2w 1)]).
Proof.
intros Bound s w(_ & M & Nn & K)E.
cbn[eval extra.OPT_MMAP]in E;destruct(FLOOKUP(locals s)k)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-.
assert(Fit:1<=w2n a<=16).
{ destruct Bound as[(-> & L & H)|[(-> & L)|(-> & L)]].
- destruct(K a A);lia.
- change(Ya s(strlit "m")a)in A;unfold Ya in M,A;rewrite M in A;injection A as <-;lia.
- change(Ya s(strlit "n")a)in A;unfold Ya in Nn,A;rewrite Nn in A;injection A as <-;lia. }
change(w2n(a-n2w 1)%w<=16);rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n a);lia].
Qed.
Lemma YlL2 {F} key m n l h:
1<=w2n n ->w2n n<=w2n m<=16 ->@Ybda F key m n l h Qb79.count_expr.
Proof.
intros Pos MN s w(_ & M & Nn & _)E;change(eval s(Op asm.Add[Op asm.Sub[Var Local(strlit "m");Var Local(strlit "n")];panLang.Const(n2w 1)])=Some(ValWord w))in E;cbn[eval extra.OPT_MMAP]in E;rewrite M,Nn in E.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some(ValWord w))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
rewrite count_value;[lia|lia|change(w2n m+1<18446744073709551616);lia].
Qed.
Section Control.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(YaAT(F:=F)key m n).
Local Abbreviation Aud:=(YaGm(F:=F)key m n).
Lemma YlL4 g b l h:w2n m<=16 ->w2n n<=16 ->h<=16 ->ordinary_with_bytes b=true ->
Aud b(fst(YbmB key g))(snd(YbmB key g)) ->Aud(While g b)l h.
Proof.
intros M N Cap O B;apply YbGL;refine(YbCo(While g b) (St 0 16)(St 0 16)(St 0 16)(St l h)(St 0 16)_ _ _);[intros s P;exact(Yd5b key m n l h s Cap P)|intros;assumption|].
eapply YfrI with(T:=St(fst(YbmB key g))(snd(YbmB key g)));[|exact O|].
- intros s w H G Nz;pose proof(YlL6 s key m n 0 16 g w M N(N.le_refl _)H G Nz)as On.
destruct(YbmB key g)as[lo hi];cbn[fst snd]in *;destruct On as(C & Mm & Nn & Bounds).
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;destruct(Bounds a A);lia.
- refine(YbCo b _ _ _ _ _ _ _ B);[intros;assumption|].
intros s Q;apply(YbpP key m n b(fst(YbmB key g))(snd(YbmB key g))s);[|exact Q].
unfold YbmB;destruct g;try reflexivity;destruct c;try reflexivity;destruct g1;try reflexivity;
destruct g2;try reflexivity;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;cbn;lia.
Qed.
End Control.

Ltac wide_divider_assignment:=
first[apply YfIh
|apply Yho9;[left;reflexivity|lia|lia]
|apply Yho9;[right;reflexivity|lia|lia]
|apply YlL3;first[solve[left;split;[reflexivity|split;closed_nat_range]]|solve[right;left;split;[reflexivity|lia]]|solve[right;right;split;[reflexivity|lia]]]
|apply YfIn;closed_nat_range
|apply YlL2;lia].
Ltac wide_divider_audit_step:=
first[solve[apply YfIs;vm_compute;reflexivity]
|apply counter_store;closed_nat_range
|apply YfIe;[discriminate|discriminate|wide_divider_assignment]
|apply YfIp;[closed_nat_range| |]
|apply YfIl;[closed_nat_range| |]
|apply YlL4;[lia|lia|closed_nat_range|vm_compute;reflexivity|]
|apply YfIj;[discriminate|discriminate|closed_nat_range|wide_divider_assignment|]
|apply YfIi;[discriminate|discriminate|discriminate|closed_nat_range|]
|apply YfIg;[discriminate|discriminate|discriminate|closed_nat_range|reflexivity|]].
Theorem YlL7 {F} m n:2<=w2n n<=w2n m ->w2n m<=16 ->
YaGm(F:=F)(strlit "i")m n(Yh guestFn_divmnu)0 16 /\
YaGm(F:=F)(strlit "j")m n(Yh guestFn_divmnu)0 16.
Proof.
intros Low Cap;split;cbn[Yh guestFn_divmnu body];repeat wide_divider_audit_step.
Qed.
End QdoL.

Module QIU.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Import Parameters.
Import QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR QnW QaL Qbc Qee.

Import Qak QaF Qe7 Qfk Qbl QDR QFD QzV Qzp QbD QaC.
Import Qaa QGc QAq Qx7.
Import QFS.
Import QcN QaZ Qbz QbB.
Import QGX QG QN.
Import QGe.
Import QbCm QbNm QZ QfI QEG.
Import QaP QbCn QrR QnH Qdf.
Import QbqU QaX.
Import QbtD QEL QGq QGd QH0.
Import Qab.
Import QIt.
Import QcgE.
Import QbWF Qb8H QcDj QcU6 QcU7 Qdq Qah QcpR QasH.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbCn QbqU QbtD QcgE QcqG QcqH QdoL.
Definition YeHc {F} root(s:state 64 F)q r addr:=forall en out ret m n,
reached root s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->
Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n<=w2n m ->w2n n<=8 /\w2n m<=16 ->
evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr.
Theorem YkhU {F}(s t:state 64 F)q r m n addr:
code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "mm")m ->Ya s(strlit "n")n ->
0<w2n n<=w2n m ->w2n m<=16 ->w2n q+8*w2n m<=w2n addr ->r<>addr ->
(forall en out ret,reached YVP s(Yh guestFn_divmnu)en ->
Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->
evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->
evaluate(YVP,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & ret & mid & Args & L & Body & _ & ->).
assert(Clock:clock s<>0)by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn YVP)in Bad;cbn[YVP evaluate_body]in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn[division_args List.map local_arg OPT_MMAP eval]in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u"))as[inp|]eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v"))as[den|]eqn:V;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(Yajt,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
assert(E:QJ.entry_call s(strlit "divmnu")division_args pc ls rt)by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn[division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(Y8x _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:Ya en(strlit "q")q /\Ya en(strlit "r")r /\Ya en(strlit "m")m /\Ya en(strlit "n")n)
by(unfold en,Ya;cbn[Yajt set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe & Re & Me & Ne).
destruct(N.eq_dec(w2n n)1)as[One|Many].
- assert(Eq:n=n2w 1)by(rewrite <-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(Ye8b en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.

Theorem Ykh7 {F}(s t:state 64 F)q r m n addr ret:
mapped s ->YTi s q r m n ->0<w2n n<=w2n m ->w2n m<=16 ->
w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached division_tail s(Yh guestFn_divmnu)en ->
Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->
evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(YaB YaKd _ s t ret eq_refl Run)as(a & Reset & Rest).
assert(L1:YTi a q r m n)by(eapply(YbAx YaKd s a q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(YRz _(YsA 4)YaKd eq_refl s a _(proj1 M)Reset)as Ga.
assert(Ma:mapped a)by exact(YP _ _ _ _ Reset M).
destruct(Yczs(strlit "r")8 _ a t r addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1(proj2 L1))Rroom Rest)as(b & Clear & Body & W).
assert(L2:YTi b q r m n)by(eapply(YbAx YbEb a b q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2)as(Qb & Rb & Mb & Nb);pose proof(YP _ _ _ _ Clear Ma)as MapB.
destruct(YaB YVP YbGN b t ret eq_refl Body)as(v & Divide & Finish).
assert(Reach:reached division_tail s YVP b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(YkhU b v q r m n addr(proj1 MapB)Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia)
(fun en out rv R=>Multi en out rv(Yn _ _ _ _ _ _ Reach R))Divide)as D.
pose proof(YRz _(YsA 4)YbGN ltac:(vm_compute;reflexivity)v t _(eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB))Finish)as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.

Theorem Ykh4 {F}(s t:state 64 F)q r m n addr ret:
mapped s ->YTi s q r m n ->0<w2n n ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached scan_suffix s(Yh guestFn_divmnu)en ->
Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->
2<=w2n n<=w2n m ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite Yald in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in * end.
assert(Lh:YTi h q r m n)by(unfold h,YTi,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(Yczs(strlit "q")16 _ h last q addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1 Lh)Qroom Body)as(g & Clear & GE & ClearMem).
assert(Lg:YTi g q r m n)by(eapply(YbAx YbEa h g q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(YP _ h g _ Clear M)as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last))in GE.
rewrite(evaluate_eqn(Seq _ _))in GE;cbn[evaluate_body]in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g))as[[exit|]u]eqn:Guard.
- injection GE as -> ->;pose proof(YRz _(YsA 4)shorter ltac:(vm_compute;reflexivity)g last _(proj1 Mg)Guard)as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(Yc9C g u m n(conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg)))))Guard)as(-> & Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite Yald;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(Ykh7 g last q r m n addr ret Mg Lg(conj Pos Le)Cap ltac:(lia)Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv(Yn _ _ _ _ _ _ Reach R)Q Rem Mm Nn);lia || assumption.
Qed.

Theorem YkhV {F}(s t:state 64 F)q r v u m addr ret:
mapped s ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "v")v ->Ya s(strlit "u")u ->
Ya s(strlit "m")m ->YNW s(strlit "d") ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->w2n v+64<=w2n addr ->
YeHc YbKX s q r addr ->evaluate(YbKX,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Q Rem V U Mm Nz Cap Qroom Rroom Vroom Multi Run.
destruct(YaB Ybvz YbkC s t ret eq_refl Run)as(a & Pack & Pair).
destruct(YdKr s a v addr(proj1 M)V Nz Vroom Pack)as(Mem & i & digit & I & Dom & Cell & Nonzero).
pose proof(Yhv _ _ _ _ Pack)as La;pose proof(YP _ _ _ _ Pack M)as Ma.
assert(Va:Ya a(strlit "v")v)by(unfold Ya;rewrite La;exact V).
destruct(YcAB a t "n" "v" (panLang.Const(n2w 8))_ v(n2w 8)ret(proj1 Ma)Va eq_refl Pair)as(n & mid & z & Nbound & Mg & Positive & Nsite & Tail & End).
specialize(Positive i digit eq_refl I Dom Cell Nonzero);change(w2n n<=8)in Nbound.
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Ma Nsite)).
assert(Bm:Ya b(strlit "m")m /\Ya b(strlit "u")u)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
destruct Bm as(Bm & Bu).
destruct(YcAB b z "mm" "u" (local_arg "m")scan_suffix u m ret(proj1 Mb)Bu Bm Tail)as(mm & mid2 & last & Mbound & Mg2 & _ & Msite & End2 & Ez).
lazymatch type of End2 with evaluate(_,?en)=_=>set(c:=en)in * end.
assert(MapC:mapped c)by(exact(path_mapped _ _ _ _ Mb Msite)).
assert(Lc:YTi c q r mm n)by(unfold YTi,c,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
assert(Reach:reached YbKX s scan_suffix c)by(eapply Yn;[eapply Yn;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]|exact Nsite]|exact Msite]).
rewrite End,Ez,(Ykh4 c last q r mm n addr ret MapC Lc ltac:(lia)ltac:(lia)Qroom Rroom).
- change(memory mid2 addr=memory s addr);rewrite(f_equal fst Mg2:memory mid2=memory b);change(memory mid addr=memory s addr);rewrite(f_equal fst Mg:memory mid=memory a);exact Mem.
- intros en out rv R Qe Re Me Ne B;exact(Multi en out rv mm n(Yn _ _ _ _ _ _ Reach R)Qe Re Me Ne B ltac:(split;lia)).
- exact End2.
Qed.

Theorem YkhY {F}(s:state 64 F)ws addr:
mapped s ->FLOOKUP(globals s)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
YeHc QAq.scan_body s(ws+n2w 216)%w(ws+n2w 352)%w addr.
Proof.
intros M W Room en out ret m n At Q R Mm Nn Length(Ncap & Cap)Run.
set(div:=Yh guestFn_divmnu)in *.
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Stable:keeps_key Yg3 YJm div=true)by reflexivity.
assert(We:FLOOKUP(globals en)Yg3=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ workspace_table_checked QAq.scan_body s div en(proj1 M)eq_refl At));exact W. }
pose proof(YfRm s en(proj1 M)At)as Fresh.
assert(Free:forall key,List.In key(map strlit["i";"j";"un";"vn"]) ->forall cap,Ybzb en key cap).
{ intros key In bound w H;unfold Ya in H;rewrite(Fresh _ In)in H;discriminate. }
assert(Ptrs:forall key off,((key=strlit "q" /\off=216) \/(key=strlit "r" /\off=352) \/(key=strlit "un" /\off=0) \/(key=strlit "vn" /\off=144)) ->
forall a e u,reached div en(panLang.Store a e)u ->Ybzb u key(w2n ws+off)).
{ intros key off Choices;apply(YfwU en div ws key off C We Stable).
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];vm_compute;reflexivity.
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+ intros w H;unfold Ya in Q,H;rewrite Q in H;injection H as <-;rewrite Yq by(pose proof(w2n_lt addr);lia);lia.
+ intros w H;unfold Ya in R,H;rewrite R in H;injection H as <-;rewrite Yq by(pose proof(w2n_lt addr);lia);lia.
+ apply Free;simpl;auto.
+ apply Free;simpl;auto. }
destruct(YlL7(F:=F)m n Length Cap)as(I & J).
assert(Idx:forall k,k=strlit "i" \/k=strlit "j" ->forall a e u,reached div en(panLang.Store a e)u ->YaAT k m n 0 16 u).
{ intros k K;assert(S:YaAT k m n 0 16 en).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros w H;split;[lia|apply(Free k ltac:(destruct K as[->| ->];simpl;auto)16 w H)]. }
destruct K as[->| ->];[exact(fun a e u=>proj2 I en u a e S)|exact(fun a e u=>proj2 J en u a e S)]. }
apply(Yhlb en out(w2n ws)addr(Some(panSem.Return ret))C Room);[|exact Run].
intros pat e u dst Member Site Dest key b w Bound H.
destruct(Idx _(or_introl eq_refl)_ _ _ Site)as(_ & Mu & Nu & Ui).
unfold Ycls,YdsL in Bound.
destruct(decide(key=strlit "q"))as[->|Nq];[injection Bound as <-;exact(Ptrs _ _(or_introl(conj eq_refl eq_refl))_ _ _ Site w H)|].
destruct(decide(key=strlit "r"))as[->|Nr];[injection Bound as <-;exact(Ptrs _ _(or_intror(or_introl(conj eq_refl eq_refl)))_ _ _ Site w H)|].
destruct(decide(key=strlit "vn"))as[->|Nv];[injection Bound as <-;exact(Ptrs _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))_ _ _ Site w H)|].
destruct(decide(key=strlit "un"))as[->|Nu0];[injection Bound as <-;exact(Ptrs _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))_ _ _ Site w H)|].
destruct(decide(key=strlit "n"))as[->|Nn0];[injection Bound as <-;unfold Ya in H,Nu;rewrite Nu in H;injection H as <-;cbn[YbNZ fst snd];lia|].
cbn[List.existsb]in Bound.
destruct(bool_decide(key=strlit "i"))eqn:Ki;[apply bool_decide_spec in Ki;subst key;injection Bound as <-;exact(proj2(Ui _ H))|].
destruct(bool_decide(key=strlit "j"))eqn:Kj;[apply bool_decide_spec in Kj;subst key;injection Bound as <-;exact(proj2(proj2(proj2(proj2(Idx _(or_intror eq_refl)_ _ _ Site)))_ H))|].
destruct(bool_decide(key=strlit "m"))eqn:Km;[apply bool_decide_spec in Km;subst key;injection Bound as <-;unfold Ya in H,Mu;rewrite Mu in H;injection H as <-;cbn[YbNZ fst snd];lia|discriminate Bound].
Qed.

Theorem YkhT {F}(s t:state 64 F)ws u m addr ret:
mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->Ya s(strlit "u")u ->
Ya s(strlit "m")m ->YNW s(strlit "d") ->w2n m<=16 ->w2n ws+640<=w2n addr ->
YeHc scan_body s(ws+n2w 216)%w(ws+n2w 352)%w addr ->
evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M W U Mm(j & limb & J & Read & Nz)Cap Room Multi E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(q & z & Q & T1 & ->).
change(eval s(Yab1 216)=Some q)in Q;rewrite(Yaiq s ws 216 W)in Q;injection Q as <-.
destruct(returned_decl _ _ _ _ _ _ _ T1)as(r & z2 & Rr & T2 & ->).
lazymatch type of Rr with eval ?st _=_=>change(eval st(Yab1 352)=Some r)in Rr;rewrite(Yaiq st ws 352 W)in Rr end;injection Rr as <-.
destruct(returned_decl _ _ _ _ _ _ _ T2)as(v & z3 & Pv & T3 & ->).
lazymatch type of Pv with eval ?st _=_=>change(eval st(Yab1 560)=Some v)in Pv;rewrite(Yaiq st ws 560 W)in Pv end;injection Pv as <-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(h:=st)in * end.
assert(Reach:reached scan_body s YbKX h).
{ unfold h;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;[exact(Yaiq s ws 216 W)|reflexivity]]|apply dec_run;[exact(Yaiq _ ws 352 W)|reflexivity]]|apply dec_run;[exact(Yaiq _ ws 560 W)|reflexivity]]. }
assert(Slots:Ya h(strlit "q")(ws+n2w 216)%w /\Ya h(strlit "r")(ws+n2w 352)%w /\Ya h(strlit "v")(ws+n2w 560)%w /\Ya h(strlit "u")u /\Ya h(strlit "m")m /\FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals s)(strlit "d"))by(unfold h,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 7).
destruct Slots as(Qh & Rh & Vh & Uh & Mh & D).
assert(Nh:YNW h(strlit "d"))by(exists j,limb;split;[exact J|split;[cbn[eval]in Read |- *;rewrite D;exact Read|exact Nz]]).
pose proof(w2n_lt addr)as Fit.
eapply(YkhV h z3 _ _ _ _ _ addr ret M Qh Rh Vh Uh Mh Nh Cap);try solve[rewrite Yq by lia;lia].
- intros en out rv mm n R;apply(Multi en out rv mm n(Yn _ _ _ _ _ _ Reach R)).
- exact T3.
Qed.

Corollary YeON {F}(s t:state 64 F)ws u m addr ret:
mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->Ya s(strlit "u")u ->
Ya s(strlit "m")m ->YNW s(strlit "d") ->w2n m<=16 ->w2n ws+640<=w2n addr ->
evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Ws U Len D Cap Room Run;apply(YkhT s t ws u m addr ret M Ws U Len D Cap Room);
[exact(YkhY s ws addr M Ws Room)|exact Run].
Qed.
End QIU.

Module Q3K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qb11 Qcqw Qc1 QlL Qoa QqT Qam QaZ Qbz Qch QcR QbB QbD QJ QG Qab QU QQ QN QT Qad QaX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition YeqH(p:prog 64):=match p with
|Seq(Store _(RField 0(Var Local k)))(Seq(Store _(RField 1(Var Local j)))_)=>bool_decide(k=strlit "enc") && bool_decide(j=strlit "enc")
|_=>false end.
Example encoder_record_route:unique_route[seq_second;seq_second;binding_tail]YeqH Yar Y7e.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YiWm {F}(s t:state 64 F)base stop hp:
YbIq s base stop hp ->evaluate(YbkT,s)=(None,t) ->YbIq t base stop hp.
Proof.
intros R Write;unfold YbkT in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(eval s _)as[idx|]in Write;[|discriminate Write];destruct(is_valid_value _ _ _ _)in Write;[injection Write as <-|discriminate Write].
pose proof R as(_ & Ptr & _ & Limit & _).
apply(Yga3 s _ _ _ hp hp R eq_refl);[cbn[set_kvar set_global set_globals globals];try rewrite FLOOKUP_UPDATE;reflexivity|unfold Yo;cbn[set_kvar set_global set_globals globals];try rewrite FLOOKUP_UPDATE;exact Ptr|lia|intros;reflexivity].
Qed.

Lemma Yjhe {F} mark k f args b(s u:state 64 F):
unique_route[binding_tail]mark(DecCall k(Comb[One;One])f args b)b ->code s=Yi ->
child_run(DecCall k(Comb[One;One])f args b)s b u ->
exists bytes len,FLOOKUP(locals u)k=Some(panSem.RStruct[ValWord bytes;ValWord len]).
Proof.
intros(((Decl & _) & _) & Tail)C Edge;inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yakc(path_mark[]mark)Yl2 Decl _ _ _ _ _ _ C E(Ybmh _ _ _ _ Tail))as Bad;discriminate Bad end.
- match goal with Sh:shape_of ?v=Comb[One;One] |- _=>destruct(QbD.YKh v Sh)as(bytes & len & ->)end.
exists bytes,len;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.

Theorem Yc3L {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y7e u ->
(exists base stop hp,YbIq u base stop hp) /\exists bytes len,FLOOKUP(locals u)(strlit "enc")=Some(panSem.RStruct[ValWord bytes;ValWord len]).
Proof.
intros Map Base Site.
destruct(Ye9 _ _ _ _ start u encoder_record_route(proj1 Map)Site)as(s & Tx & q & z & [= <-] & E1 & q2 & enc & [= <-] & E2 & q3 & out_ & [= <-] & E3 & _ & <-).
assert(First:evaluate(Yfaa,s)=(None,z))by(inversion E1;subst;assumption).
assert(Index:evaluate(YbkT,z)=(None,enc))by(inversion E2;subst;assumption).
assert(FreshAt:reached QG.entry_call start fresh_tx_call s)by(eapply reached_child;[exact Tx|rewrite YdWW;apply seq_left_run]).
destruct(Ycxn start s z Map Base FreshAt First)as(base & stop & Ts & Ptr & Al & R & Rows).
assert(Init:YbIq z base stop stop)by(split;[exact Ts|split;[exact Ptr|split;[lia|split;[lia|exact Rows]]]]).
pose proof(YiWm z enc _ _ _ Init Index)as Ready.
assert(Me:mapped enc)by(exact(YP _ _ _ _ Index(YP _ _ _ _ First(path_mapped _ _ _ _ Map Tx)))).
split;[|exact(Yjhe YeqH _ _ _ _ enc out_(proj2(proj2 encoder_record_route)) (proj1 Me)E3)].
destruct(YoS[]YeqH _ _ _ _ _ Y7e enc out_(proj2(proj2 encoder_record_route)) (proj1 Me)E3)as(pc & ls & rt & v & last & (vs & A & L & _) & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "encode_transaction")=Some([(strlit "tx",One)],(Yh guestFn_encode_transaction,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
destruct(YiBb(set_locals ls(dec_clock enc))last base stop stop v Me Ready Run)as(next & Keep).
exists base,stop,next;exact Keep.
Qed.
End Q3K.

Module QBb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QOu Q3K Qtm Qdb Qd5 QaM Qam Qag Qb11 QqT Qoa QlL QaZ QJ QG QU QZ Qad QY Qae QhD QaX QaF Qabb Qab QQ QN QT.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Definition YdV6(p:prog 64):=match p with DecCall k _ f _(Seq(panLang.Call _ h _)_)=>
bool_decide(k=strlit "sender")&&bool_decide(f=strlit "alloc")&&bool_decide(h=strlit "recover_sender_with_chain_id")|_=>false end.
End QBb.

Module QD9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QOu Q3K Qtm Qdb Qd5 QaM Qam Qag Qb11 QqT Qoa QlL QaZ QJ QG QU QZ Qad QY Qae QhD QaX QaF Qabb Qab QQ QN QT.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Import QBb Qbz Qat Qae QbL Qav.
Definition Yc4M(p:prog 64):=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "recover_sender_with_chain_id")|_=>false end.
Example recovery_sender_route:unique_route[binding_tail]Yc4M YB1 sender_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QD9.

Module QDT.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Definition before_digit_output_calls(f:funname):=YFF f ||bool_decide(f=strlit "u256_ws_init").
Example digit_output_init_exclusion:
forallb(YaE Yid before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YecA {F} a b(s dest:state 64 F)p:
code s=Yi ->Yid(Seq a b)=false ->excludes_site Yid before_digit_output_calls a=true ->Yid p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ digit_output_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YjYf {F}(s u:state 64 F)p:
mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)Yg3=Some(ValWord(n2w 0)) ->
Yid p=true ->reached QG.entry_call s p u ->
exists ws,(forall q t,reached p u q t ->FLOOKUP(globals t)Yg3=Some(ValWord ws)) /\YaG(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YaTr Yf2 _ entry u p C eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YaTr Ymg _ a u p Ca eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YaTr YmB _ b u p Cb eq_refl eq_refl Mark T2)as(c & Sponge & T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(YecA(discard "ssz_init" [])_ c u p Cc eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(YecA(discard "mpt_init" [])_ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(YecA Yab2 _ e u p Ce eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(YW8,a)=(None,e))by(unfold YW8;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(YP _ _ _ _ Mem M)as Ma.
destruct(YbnZ _ _ None Ma(Yyi entry a M Base Mem)Before Logic.I)
as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)Yg3=Some(ValWord(n2w 0))).
{ rewrite(Yapk YW8 _ _(proj1 Ma)eq_refl Before),
(Yapk Yf2 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybta e f ws Ce H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split;[intros q t R;exact(Stable q t(Yn _ _ _ _ _ _ T6 R))|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed & _).
refine(Ym0 after_workspace f(w2n ws+640)Cf _ Yid(proj2 output_record_floor_checks)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yaa ws(n2w 640));auto)p u T6 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End QDT.

Module QDJ.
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
Import QN QT QJ Qaf Qfo Qt2 QAm QpY QdF.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QDx QDa Qlt Qoa Qaw QQ Qab Qw3 Qff QbY Qa0 Qee QaL QU Qaa.
Import QIU QEL QAq QnH QZ QHH QpY Qaf Qfo Qt2.
Definition Yaeh:=Yh guestFn_fn_mul.
Definition Ybwl(f:funname):=bool_decide(f=strlit "u256_to_digits") ||(bool_decide(f=strlit "digits_divmod")||bool_decide(f=strlit "trap_with")).
Example scalar_product_writers_checked:effect_body YawI(fun _ _=>false)(returning_tree Ybwl 12)Yaeh=true.
Proof. vm_compute;reflexivity. Qed.
Definition YkhZ {F}(en:state 64 F) (ws:word64):=
(forall u,reached Yaeh en(Yh guestFn_u256_to_digits)u ->
exists p,Ya u(strlit "p")p /\w2n p+64<=w2n ws+640) /\
(forall u,reached Yaeh en QAq.scan_body u ->exists buf m,
FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\Ya u(strlit "u")buf /\Ya u(strlit "m")m /\
YNW u(strlit "d") /\w2n m<=16).
Theorem Yk0e {F}(en z:state 64 F)ws a rv:
mapped en ->w2n ws+640<=w2n a ->YkhZ en ws ->
evaluate(Yaeh,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Bound(Pack & Dig)Run.
assert(Front:YaKn Yaeh en a Ybwl).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look(Yh guestFn_u256_to_digits).
destruct(Pack _ At)as(p & Ptr & Fit).
apply(Ycnd _ _ _ digit_offsets u t p a(Some(panSem.Return v))Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look(Yh guestFn_trap_with);exact(f_equal(fun mem=>mem a)(YcEd u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look(Yh guestFn_digits_divmod).
destruct(Dig _ At)as(buf & m & W & U & L & N & Cap).
exact(YeON u t ws buf m a v(path_mapped _ _ _ _ M At)W U L N Cap Bound Body). }
exact(YaGb _ en a(proj1 M)YawI(fun _ _=>false)
(returning_tree Ybwl 12)(Yb9s _ _ en a(proj1 M)Front 12)(Yb29 _ en a)
ltac:(intros;discriminate)_ scalar_product_writers_checked _ _ _(reached_root _ _)Run Logic.I).
Qed.
End QDJ.

Module Qa0Z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU QZn Qex.
Open Scope N_scope.


Import QaP.
Fixpoint tail_framed key(p:prog 64) : bool :=
match p with
| Assign Local name _=>negb(bool_decide(key=name))
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>tail_framed key b
| Seq a b | If _ a b=>tail_framed key a && tail_framed key b
| Call None _ _=>true
| Call(Some(None,None))_ _=>true
| Call(Some(Some(Local,name),None))_ _=>negb(bool_decide(key=name))
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | StoreByte _ _ | Assign Global _ _=>true
| _=>false end.
Lemma YfdB {F} key p : tail_framed key p=true -> @Ya5E F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply YbA9,IHp,C].
all: intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
eapply(Ya8x key m st u);[exact(IHp C _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as <- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[|reflexivity];cbn[tail_framed]in C;cbn[set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[tail_framed]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
- destruct(eval st e)as[[[w]|xs|nm xs]|],(eval st e0);try solve[injection E as <- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- destruct(eval st e)as[[[a]| |]|],(eval st e0)as[[[b]| |]|];try solve[injection E as <- <-;reflexivity].
destruct(mem_store_byte _ _ _ _ _);injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+ injection E as <- <-;exact(IHp1 A _ _ _ U ok).
+ rewrite(IHp2 B _ _ _ E ok);exact(IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ E ok)|exact(IHp2 B _ _ _ E ok)].
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all: destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- <-;contradiction];
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as <- <-;contradiction];
destruct(negb _);[injection E as <- <-;contradiction|].
+ destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-.
cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[tail_framed]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
+ injection E as <- <-;reflexivity.
+ injection E as <- <-;contradiction.
- destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as <- <-.
eapply(Ya8x key m st u);[exact(IHp C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as <- <-;contradiction];destruct(_ && _)%bool;injection E as <- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;contradiction.
Qed.
End Qa0Z.

Module QauX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QbB.
Import QaZ QaP.
Import Qbz Qa0Z.
Fixpoint branch_slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::rest,Seq a b=>tail_framed key a &&branch_slot_route key rest a
|conditional_yes::rest,If _ a _=>true &&branch_slot_route key rest a
|conditional_no::rest,If _ _ b=>true &&branch_slot_route key rest b
|seq_second::rest,Seq a b=>tail_framed key a &&branch_slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&branch_slot_route key rest b
|_,_=>false end.
Theorem YcgZ {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
branch_slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(Ye5 _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;first[apply andb_true_iff in Frame as(Safe & Next)|rename Frame into Next];
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(YfdB _ _ Safe);[eassumption|exact Logic.I].
+ inversion Edge;subst;[reflexivity|];eapply(YfdB _ _ Safe);[eassumption|exact Logic.I].
+ inversion Edge;reflexivity.
+ inversion Edge;reflexivity.
+ inversion Edge;subst;cbn[set_var set_locals locals];apply Y0p;exact Safe.
+ destruct(YoS _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc & ls & rt & val & z & _ & _ & ->).
cbn[set_var set_locals locals];apply Y0p;exact Safe.
Qed.
End QauX.
