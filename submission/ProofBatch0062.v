From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0046 ProofBatch0043 ProofBatch0037 ProofBatch0013 ProofBatch0004 ProofBatch0005 ProofBatch0009 ProofBatch0042 ProofBatch0038 ProofBatch0012 ProofBatch0022 ProofBatch0030 ProofBatch0018 ProofBatch0026 ProofBatch0044 ProofBatch0015 ProofBatch0053 ProofBatch0049 ProofBatch0023 ProofBatch0047 ProofBatch0006 ProofBatch0056 ProofBatch0055 ProofBatch0054 ProofBatch0058 ProofBatch0028 ProofBatch0039 ProofBatch0057 ProofBatch0061 ProofBatch0051 ProofBatch0034 ProofBatch0036 ProofBatch0024 ProofBatch0001 ProofBatch0035 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0041 ProofBatch0003 ProofBatch0007 ProofBatch0011 ProofBatch0027 ProofBatch0045 ProofBatch0033 ProofBatch0019 ProofBatch0020 ProofBatch0060 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.

Module QrT.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz QPs Qcd QaA.
Import QeE QYO Q39.
Definition YfC {F}(s:state 64 F)(tx buf:word 64):=
exists hp item,Yo s hp /\Yaj s tx 40(Yv item) /\YaM s hp item /\
Yas item=52 /\ w2n buf+59<=w2n(Yv item).
Lemma Yxr {F}(s t:state 64 F)tx buf:
YfC s tx buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
memory t=memory s ->YfC t tx buf.
Proof.
intros(hp & item & Ptr & (D & G) & Row & Size & Older)Gl Dom Byte Mem;exists hp,item.
split;[unfold Yo;now rewrite Gl|split;[split;[now rewrite Dom|unfold Yj in *;now rewrite Mem]|]].
exact(conj(Yhs s t _ _ Mem Dom Byte Row)(conj Size Older)).
Qed.
Lemma YaCc {F}(s t:state 64 F)tx buf:
YfC s tx buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
YfC t tx buf.
Proof.
intros(hp & item & Ptr & (D & G) & Row & Size & Older)Floor Fit Gl Dom Byte W.
exists hp,item;split;[unfold Yo;now rewrite Gl|split].
- split;[now rewrite Dom|unfold Yj in *;rewrite W;[exact G|right;rewrite Yq by lia;lia]].
- split;[|exact(conj Size Older)].
apply(Yed s t hp item Row Dom Byte).
pose proof Row as((Base & Width & Stride & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _) & _).
destruct Layout as((F0 & N0 & O0) & K0 & K1 & _).
intros b n a[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]] [Low Top];apply W;right;unfold YcT in *;nia.
Qed.
End QrT.

Module QZy.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Theorem Yhvo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf hp r key value ret:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
Yo s hp ->Ybb s hp r ->
Yat owns r ->(forall q,YaM s hp q ->Yaj s tx 40(Yv q) ->Yat(YV q)r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfC t tx buf.
Proof.
intros owns(h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
(h0 & q & P0 & Slot & Row & Size & Low)Ptr Ready Outside Peers M T K V Run.
unfold Yo in H,P0;rewrite Ptr in H,P0;injection H as <-;injection P0 as <-.
pose proof(YjU s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(Yoy s t hp ret M Ptr Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L & N & End).
rewrite(W tx 72 _ L N End(proj1(YeZ _ _)Outside tx 72 O));[exact Cell|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size Low)];apply(YpT t hp stop q(proj1 Span)).
apply(Yed s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base & WidthQ & Stride & Rep) & _).
destruct(Ycu s hp _ _ _ _ Rep Base Stride b len Seg)as(L & N & End).
exact(W b len a L N End(proj1(YeZ _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem Yb9S {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf o row tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
List.In row(owner_rows o) ->record_key_size row=20 ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfC t tx buf.
Proof.
intros Tables Cache Member Width Slot M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\YaP s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & target & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as ->.
assert(It:List.In target((old++fresh)++warm))by(rewrite ListEq;apply in_elt).
destruct(proj1 Group target It)as(Ready & Away).
apply(Yhvo s t bs pl rows n bo arr tx log builder msg fence first buf hp target key value ret Tables Cache H Ready Away);try assumption.
intros q Row Qslot.
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh code_row Tx Mem)as(prefix & actual & suffix & Id & ((_ & Cell) & Sz & _)).
assert(Iq:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Id;apply in_elt).
assert(Eq:q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Iq)));pose proof(proj2 Qslot)as S;change(Yj s tx 40=Word(Yv actual))in Cell;congruence).
subst q;apply(proj2 Group target actual It Iq);intro Same.
pose proof(Ya6 s hp hp target actual Ready(proj1(proj1 Group actual Iq))Same)as ->.
change(Yas actual=52)in Sz;lia.
Qed.
End QZy.

Module Qwh.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import QZy.
Lemma YiI {F}(s t:state 64 F)tx buf:
Yl t=Yl s ->YfC s tx buf ->YfC t tx buf.
Proof.
intros E C;exact(Yxr s t _ _ C(f_equal(@globals 64 F)E) (f_equal(@memaddrs 64 F)E) (f_equal(@be 64 F)E) (f_equal(@memory 64 F)E)).
Qed.
Theorem Y0A {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf row name key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
List.In row tx_rows ->record_key_size row=20 ->mapped s ->Ya s(strlit name)key ->
evaluate(YdR(record_offset row)name,s)=(None,t) ->YfC t tx buf.
Proof.
intros G C Member Width M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t(record_offset row)name tx(Yv item)key(proj1 M)TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yv item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
apply(YiI fin t _ _ Exit).
exact(Yb9S en fin bs pl rows n bo arr tx log builder msg fence first buf transaction_fields row _ key(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YiI s en _ _ Entry C)Member Width SlotE Me T K V Body).
Qed.
Import Qbb QlY.
Theorem Ya2p {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YfC t tx buf.
Proof.
intros G C M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Field:Yj en bs(record_offset row)=Word(Yv item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
apply(YiI fin t _ _ Exit).
exact(Yb9S en fin bs pl rows n bo arr tx log builder msg fence first buf block_fields row _ key(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YiI s en _ _ Entry C)Member eq_refl Field Me T K V Body).
Qed.
End Qwh.

Module Qg6.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz QPs Qcd QaA.
Import QeE QYO Q39.
Import QrT.
Import Qwh.
Import Qbb QlY.
Definition YcB {F}(s:state 64 F)bs:=
exists hp item,Yo s hp /\Yaj s bs 72(Yv item) /\YaM s hp item /\Yas item=20.
Lemma YmT {F}(s t:state 64 F)bs:Yl t=Yl s ->YcB s bs ->YcB t bs.
Proof.
intros E(hp & item & H & S & Row & Width);exists hp,item;split;[change(Yo(Yl t)hp);now rewrite E|].
split;[change(Yaj(Yl t)bs 72(Yv item));now rewrite E|exact(conj(YhL s t _ _ E Row)Width)].
Qed.
Theorem Y5F {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->YcB s bs ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t /\YcB t bs.
Proof.
intros R Tables(hp & item & Ptr & Slot & Row & Size)High Fit M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yv item))
by(change(Yj(Yl en)bs 72=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YbO5 en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaC item hp key(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YhL s en hp item Entry Row)Pe Al Limit ltac:(right;rewrite Size;auto)Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
split;[eapply Ycd;[exact Exit|exact Rt]|].
apply(YmT fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yj in *;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(Yl en)(bs+n2w 72)%w=Word(Yv item));rewrite Entry;exact Slot.
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qg6.

Module QKh.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz QPs Qcd QaA.
Import QeE QYO Q39.
Import QrT.
Import Qwh.
Definition YXW {F}(s:state 64 F)tx:=
exists hp item,Yo s hp /\Yaj s tx 8(Yv item) /\YaM s hp item /\Yas item=20.
Lemma Y0B {F}(s t:state 64 F)tx:Yl t=Yl s ->YXW s tx ->YXW t tx.
Proof.
intros E(hp & item & H & S & Row & Width);exists hp,item;split;[change(Yo(Yl t)hp);now rewrite E|].
split;[change(Yaj(Yl t)tx 8(Yv item));now rewrite E|exact(conj(YhL s t _ _ E Row)Width)].
Qed.
Theorem Yarr {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->YXW s tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->Ya s(strlit "addr")key ->evaluate(YdR 8 "addr",s)=(None,t) ->
R t /\YXW t tx.
Proof.
intros R Tables(hp & item & H & Slot & Row & Width)High Fit M Key Run.
destruct(YeFM s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key item hp Tables(or_introl eq_refl)Slot H Row
ltac:(right;rewrite Width;auto)M Key Run)as(Rt & (stop & target & Hp & Span & Addr & Sz & Done) & Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h & old & fresh & warm & P & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in *;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QKh.

Module QeR.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panSem.
Import QaA Qbb QY Qjc QKh Qg6 QaI Qa9 Qac QbW QbI QaG Qaq Qar QaO Qad Qbm QaT QeE Qcd.
Open Scope N_scope.

Definition YbS {F}(s:state 64 F)bs tx:=YXW s tx /\YcB s bs.
Lemma YdD {F}(s t:state 64 F)bs tx:Yl t=Yl s ->YbS s bs tx ->YbS t bs tx.
Proof. intros E(A & B);exact(conj(Y0B s t _ E A)(YmT s t _ E B)). Qed.
Lemma YDv {F}(s t:state 64 F)bs tx:
YbS s bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->YbS t bs tx.
Proof.
intros(A & B)G D End Mem.
assert(Carry:forall base off,(exists hp r,Yo s hp /\Yaj s base off(Yv r) /\YaM s hp r /\Yas r=20) ->
exists hp r,Yo t hp /\Yaj t base off(Yv r) /\YaM t hp r /\Yas r=20).
{ intros base off(hp & r & H & (Dom & Cell) & Row & Size);exists hp,r;split;[unfold Yo;now rewrite G|].
split;[split;[now rewrite D|unfold Yj in *;now rewrite Mem]|exact(conj(Yhs s t _ _ Mem D End Row)Size)]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Theorem YaDr {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YbS s bs tx ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
Yj t tx 8=Yj s tx 8 ->Yj t bs 72=Yj s bs 72 ->
(forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->Yaj s base off(Yv q) ->
YaM s hp q ->Yat owns q ->forall b n a,YV q b n ->YA b n a ->memory t a=memory s a) ->
YbS t bs tx.
Proof.
intros owns(h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds) (A & B)Ptr Next Grow Dom Byte TxC BsC Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(Carry:forall base row rs items,
(base=bs /\record_offset row=72 \/base=tx /\record_offset row=8) ->
(forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaP s base)rs items ->List.In row rs ->
(exists h q,Yo s h /\Yaj s base(record_offset row)(Yv q) /\YaM s h q /\Yas q=20) ->
exists h q,Yo t h /\Yaj t base(record_offset row)(Yv q) /\YaM t h q /\Yas q=20).
{ intros base row rs items Which Side Bind Member(hq & q & P & S & R & Width).
unfold Yo in P;rewrite Ptr in P;injection P as <-.
destruct(Ybg s base rs items row Bind Member)as(pre & actual & post & E & ((_ & Fld) & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite E;apply in_elt).
destruct(proj1 Group actual I)as(Ra & Away).
assert(Eq:q=actual)by(apply(Ya6 s hp hp q actual(proj1 R)Ra);pose proof(proj2 S);congruence);subst actual.
exists stop,q;split;[exact Next|split].
- destruct S as(D & C);split;[now rewrite Dom|destruct Which as[(-> & Ofs)|(-> & Ofs)];rewrite Ofs in *;congruence].
- split;[apply(YpT t hp stop q Grow);apply(Yed s t _ _ R Dom Byte);exact(Keep base _ q Which S R Away)|exact Width]. }
split.
- apply(Carry tx(Build_record_table 8 20 24 32)tx_rows fresh);[right;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact A].
- apply(Carry bs YaC(block_rows++[YaC])old);[left;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact B].
Qed.
End QeR.

Module QW9.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import QbW Qmy Ql2 QPs QxW QeE Qa9.
Import QZy.
Import Qjc.


Lemma YaWJ {F}(s t:state 64 F)hp stop tx buf:
YfC s tx buf ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YfC t tx buf.
Proof.
intros(h & item & H & (D & G) & R & Width & Lo)Ptr New Grow End Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact G|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]].
- split;[|exact(conj Width Lo)];apply(YpT t hp stop item Grow).
apply(Yed s t hp item R Dom Byte);intros b len a Seg[L E].
pose proof R as((Base & Wi & Stride & Rep) & _).
destruct(Ycu s hp _ _ _ _ Rep Base Stride b len Seg)as(_ & _ & Roof);apply Keep;lia.
Qed.
End QW9.

Module Q4a.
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
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QPB Qcj QtZ QgW Qap QbA QfY QsA QbbW Q2z.
Lemma Ycye {F}(s t dispatch:state 64 F)child msg:
YG child ->w2n msg+176<=dimword 64 ->
(forall f,f=168 \/f=176 ->Yf0 dispatch(child+n2w f)%w) ->
(forall addr,Ykd dispatch msg addr ->memory t addr=memory s addr) ->
Ybf s child msg ->Ybf t child msg.
Proof.
intros(Low & End & _)Room Ord W(Ac & St);change(w2n child+280<=2965299200)in End.
assert(C:forall f,f=168 \/f=176 ->Y8(memory t)child f=Y8(memory s)child f).
{ intros f Fld;unfold Y8;f_equal;apply W;right;split;[rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia|exact(Ord _ Fld)]. }
assert(M:forall f,f+8<=176 ->Y8(memory t)msg f=Y8(memory s)msg f).
{ intros f Off;unfold Y8;f_equal;apply W;left;unfold YA;rewrite Yq by lia;lia. }
unfold Ybf;rewrite !C,!M by(auto || lia);auto.
Qed.
Theorem Yivy input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv child floor a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaR st bs tx msg fence first owns ->w2n YF<=w2n bs ->
Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a) ->
YeH st floor child a b ->Ybf st child msg ->YG child ->
w2n bs<=w2n(Yv a) ->w2n bs<=w2n(Yv b) ->(forall f,f=168 \/f=176 ->Yf0 dispatch(child+n2w f)%w) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
exists hp,YeH last hp child a b /\Ybf last child msg.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query R Links Fr LA LB Order Run Time.
pose proof(Yn _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yeo3 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time)as(EndG & Changed).
pose proof G as(h0 & o0 & f0 & w0 & _ & _ & _ & _ & _ & _ & MsgEnd & First & _).
assert(LinksT:Ybf last child msg)by(apply(Ycye st last dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Order Changed Links)).
destruct(YoL _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- exists floor;split;[exact(Yh5 st last _ _ _ _ Eq R)|exact LinksT].
- assert(MarkG:YaR en bs tx msg fence first owns)by(change(YaR(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yh5 st en _ _ _ _ Entry R)as Ren.
pose proof(Ym7 st en _ _(f_equal(@memory _ _)Entry)Links)as Le.
pose proof(Ybvv en bs pl rows n bo arr tx log builder msg fence first owns MarkG Cover)as Runtime.
destruct(YDx en bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime Ren(proj1 Le)(proj2 Le))as(hp & Ptr & Al & Hi & Reb).
pose proof(YcgD en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Runtime Ptr Fr Reb(proj1 Le)(proj2 Le)Key Mark)as RowsF.
destruct(YbhU en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
pose proof(YeJI en fin bs tx msg fence first owns child MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr Kept Le)as Lf.
pose proof(Ym7 fin before _ _(f_equal(@memory _ _)Next)Lf)as Lw.
pose proof(Yh5 fin before _ _ _ _ Next RowsF)as Rw.
assert(Gw:YaR before bs tx msg fence first owns)by(change(YaR(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(Ybvv before bs pl rows n bo arr tx log builder msg fence first owns Gw Cover)as Rt.
destruct(YDx before bs pl rows n bo arr tx log builder msg fence first child hp a b Rt Rw(proj1 Lw)(proj2 Lw))as(next & Hn & An & Roof & Rn).
pose proof Gw as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ EntryD AtW))as End;rewrite Read in End;cbn[snd]in End.
pose proof(YfRb input ctxt s0 k sys dispatch before done_ lower bs child next a b rv D Sys EntryD AtW U P Bs Hn Roof Floor LA LB Fr Order Rn Read ltac:(lia))as Finished.
exists next;exact(conj(Yh5 done_ last _ _ _ _ Exit Finished)LinksT).
Qed.
End Q4a.

Module Q4J.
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
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QPB Qcj QtZ QgW Qap QbA QfY QsA QbbW Q2z.
Lemma YdKf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns child floor a b row key name:
(forall base len,YR bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->
mapped s ->YaR s bs tx msg fence first owns ->YG child ->YeH s floor child a b ->Ybf s child msg ->
List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall c,Yct key(record_key_size row)c ->exists base len,owns base len /\YA base len c) ->
evaluate(YdR(record_offset row)name,s)=(None,t) ->
YaR t bs tx msg fence first owns /\Ybf t child msg /\exists hp,YeH t hp child a b.
Proof.
intros Cover M G Fr R Links I K Fit Query Run.
destruct(Y8q s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G I K Fit Query Run)as(Gt & W).
pose proof(Ybvv s bs pl rows n bo arr tx log builder msg fence first owns G Cover)as Runtime.
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime R(proj1 Links)(proj2 Links))as(hp & Ptr & Al & Limit & Rh).
split;[exact Gt|split;[exact(YeJI s t bs tx msg fence first owns child G(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr W Links)|]].
exists hp;exact(Ybl5 s t bs pl rows n bo arr tx log builder msg fence first hp child a b row key name M Runtime Ptr Fr Rh(proj1 Links)(proj2 Links)I K Run).
Qed.
End Q4J.

Module Q4b.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QaA Qa6.
Import QcP.
Import QEH Qaq.
Definition message_external_word(msg a:word 64):=YA msg 176 a \/w2n Yy<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:
YaR s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->YGr owns a /\w2n tx<=w2n a.
Proof.
intros(hp & old & fresh & warm & H & Al & Hi & Bf & Tf & Mf & Top & First & _)Reg[Cell|High].
- destruct Cell as(L & E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Import QgW QsA QfY QtZ QD8 Qcj Q2z Qap QbA Qbg.
Theorem YfE8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret floor child account storage:
let buf:=YE bs in mapped s ->YaR s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YG child ->YeH s floor child account storage ->Ybf s child msg ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,YeH t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data)Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Ya6W s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(Ym7 s en child msg(f_equal fst Before)Links)as Le.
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
let Gentry:=fresh "Gentry" in pose proof(Ybvv en bs pl rows n bo arr tx log builder msg fence first owns Ge0 Cover)as Gentry;
destruct(YaaA entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage(Ycd en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Gentry)(Yh5 en entry _ _ _ _ eq_refl Re)Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Rz & Lz);
pose proof(YdKd entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
pose proof(Ybvv u bs pl rows n bo arr tx log builder msg fence first owns Gz0 Cover)as Runtime.
pose proof(Yh5 z u _ _ _ _ eq_refl Rz)as Ru.
destruct(YDx u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru(proj1 Lz)(proj2 Lz))as(h & H & Al & Lim & R).
pose proof(Ybl5 u mid bs pl rows n bo arr tx log builder msg fence first h child account storage(Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz)ltac:(cbn;tauto)Key Write)as Rm.
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Q4b.

Module QacX.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Theorem YalE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Ready:Ybb en hp item).
{ pose proof(Yki s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YJ9 en fin hp item key(n2w 1)ret Ready Ptr Limit Me T Key V Body)as High.
intros a Big;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End QacX.

Module QaDl.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz QPs Qcd QaA.
Import QeE QYO Q39.
Import QrT.
Theorem Yjtj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->YfC s tx buf ->mapped s ->Ya s(strlit "k")buf ->evaluate(YdR 40 "k",s)=(None,t) ->
R t /\YfC t tx buf.
Proof.
intros R Tables(hp & item & Ptr & Slot & Row & Size & Older)M Key Run.
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YeFM s t bs pl rows n bo arr tx log builder msg fence first code_row "k" buf item hp Tables Member Slot Ptr Row
ltac:(left;left;rewrite Size;lia)M Key Run)as(Rt & (stop & target & Hp & Span & Addr & Sz & Done) & Keep).
split;[exact Rt|exists stop,target].
pose proof Tables as(h & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
split;[exact Hp|split;[|rewrite Addr,Sz;exact(conj Done(conj Size Older))]].
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in *;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QaDl.

Module QUA.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import Qbf Q39 QfY QacX QaG.
Import QrT QaDl.
Lemma YPP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->
memaddrs t=memaddrs s ->be t=be s ->Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Data Dom Byte;pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & Rest).
pose proof(f_equal snd Data:globals t=globals s)as G.
refine(YTM s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ Dom Byte _).
- unfold Yo;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;exact(f_equal(fun pair=>fst pair a)Data).
Qed.
Theorem YdUb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->YfC s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
R t /\YfC t tx buf.
Proof.
intros buf R Tables Cache Lo Floor M Buf Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[eapply YPP;eassumption|exact(Yxr s t _ _ Cache(f_equal snd Data)D B(f_equal fst Data))].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YTM s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yo;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ce:YfC en tx buf)by(apply(Yxr s en _ _ Cache Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around);
assert(Rentry:R entry)by(eapply(Ycd en entry);[reflexivity|exact Re]);
pose proof(Yatw entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz;
assert(Centry:YfC entry tx buf)by(exact(Yxr en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl));
pose proof(YaCc entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycd z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:YfC u tx buf)by(exact(Yxr z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct(Yjtj u mid bs pl rows n bo arr tx log builder msg fence first buf Ru Cu Mu Key Write)as(Rmid & Cmid).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split;[exact(YPP mid t _ _ _ _ _ _ _ _ _ _ _ _ Rmid All D B)|exact(Yxr mid t _ _ Cmid Gl D B Mem)].
Qed.
End QUA.

Module QaqM.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QVn QaZL QbfH QbhG Qlx Qli.
Import Qoi.
Definition YbgH {F}(s:state 64 F)r:=
exists pos frontier live tag root,0<w2n pos /\YqJ s r pos frontier live tag[]root.
Theorem Yf4m {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let cap:=YcT a in let size:=Yas r in
Ybb s hp r ->0<w2n pos ->YqJ s r pos frontier live tag[]root ->w2n frontier=cap ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yoi tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r)key size ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(YaM t hp r /\YbgH t r) \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp nodes order) /\YbgH t(relocated_row r hp nodes order).
Proof.
intros a tab cap size(Base & Width & Wide & Min & Ak & An & Ao & End & Rep)Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(YbJm s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold YsZ in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,YcT,a;lia).
destruct(YgT1 s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)(table_lanes r)cap frontier value key ret Ready(proj1 Nx)AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)
as[Same|(ns & ord & New & ks' & ns' & ord' & stop & KCell & NCell & OCell & Aks & Ans & Aord & Hp & Stop & Top)].
- left;destruct(Ycrm t r pos frontier Same Bal Nx)as(l & g & rt & Link).
split.
+ split;[exact(conj Base(conj Width(conj Wide(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
+ exists pos,frontier,l,g,rt;exact(conj Pos Link).
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite Yq by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !Yq by(rewrite ?Yq by lia;lia);lia).
assert(Bal':YsZ cnt next[])by(unfold YsZ;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=YcT(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(Ycrm t q cnt next New Bal' Nx')as(l & g & rt & Link).
pose proof Link as(Lt & _);destruct Lt as(_ & _ & _ & _ & _ & _ & _ & (_ & Ks) & (_ & Ns) & _ & (_ & Os)).
change(Yj t tab 32=Word hp)in Ks;change(Yj t tab 40=Word ns)in Ns;change(Yj t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as <-;rewrite Ns in NCell;injection NCell as <-;rewrite Os in OCell;injection OCell as <-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split;[split|exists cnt,next,l,g,rt;split;[lia|exact Link]]]].
+ split;[exact Base|split;[exact Width|split;[exact Wide|apply(YaaD t q stop cnt next l g[]rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+ right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.

Theorem YiXC {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let cap:=YcT a in let size:=Yas r in
Ybb s hp r ->0<w2n pos ->YqJ s r pos frontier live tag[]root ->w2n frontier=cap ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yoi tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r)key size ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaM t hp r \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp nodes order) /\YbgH t(relocated_row r hp nodes order).
Proof.
intros a tab cap size Ready Pos Row Full Heap Align Limit Region Map T V K Run.
destruct(Yf4m s t hp r pos frontier live tag root key value ret
Ready Pos Row Full Heap Align Limit Region Map T V K Run)as[(Same & _)|Grown].
- left;exact Same.
- right;exact Grown.
Qed.
End QaqM.

Module Qapo.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp Qli Qbf.
Import QrC.
Import QaqM QbT.
Definition YbN3 {F}(s:state 64 F)(hp:word 64)r key:=
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in
YaJ5 tab(array_order a)(YcT a)key hp size \/
(YbgH s r /\Yoi tab hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride r)key size).

Lemma YkGd {F}(t:state 64 F)stop r keys nodes order key:
let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in
Yoi(Yv r)keys(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride r)key(Yas r) ->
w2n keys<=w2n stop ->YaM t stop q ->YbgH t q ->YbN3 t stop q key.
Proof.
intros a q(Foot & End & _)Grow((Base & Width & Str & Min & Ak & An & Ao & Roof & pos & next & live & slots & Lay & Rest) & Shape)Fresh.
right;split;[exact Fresh|];split.
- intros addr Word;destruct(Foot addr Word)as(B & H);split;[lia|exact H].
- split;[change(w2n key+Yas r<=w2n stop);lia|].
exact(YbMS t(Yv q)keys nodes order pos(Yas q)(table_stride q)(YcT(table_arrays_at q))key Lay Foot End).
Qed.
End Qapo.

Module Qar4.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp QbT Qli Qbf.
Import QrC.
Import QaqM Qapo Ql2.
Theorem YgRQ {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YaJ5 tab(array_order a)(YcT a)key hp size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaM t hp r \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp nodes order) /\YbN3 t stop(relocated_row r hp nodes order)key.
Proof.
intros a tab size(Ready & Shape)Heap Al Lim Relative M T K V Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
destruct(YaQ1 s tab hp(array_keys a)(array_nodes a)(array_order a)pos0(YcT a)key size(Qar.table_stride r)Lay0 End0 Al Relative)as(Sep & Q).
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_ & Bound & _);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{ left;exact(proj2(YaGV s t hp r value ret Ready Empty M T V Run)). }
set(cap:=YcT a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- destruct(YiXC s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run)as[Same|(ns & ord & stop & Ptr & Align & Grown & Fresh)].
+ left;exact Same.
+ destruct(Yoy s t hp ret M Heap Al Lim Run)as(_ & h & H & _ & Span).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
right;exists ns,ord,stop;split;[exact Ptr|split;[exact Align|split;[exact Grown|]]].
exact(YkGd t stop r hp ns ord key Q(proj1 Span)Grown Fresh).
- left;pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Y9K frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YsZ in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcT in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(Ycwz s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p & d & New)].
+ split;[exact(conj Base(conj Width(conj Step(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+ pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qar4.

Module Qdmz.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import Qaas QabX QalM Qamk Qaml Qfu QahP Qk3 QkU Q8k.
Import Qaii Qam8 QVn.
Import QcTx Qfp.
Theorem YkB2 {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>QkU.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag[]root ->w2n frontier+2<=cap ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
YEY s ns bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YNU tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YqJ t r(pos+n2w 1)%w((ni+n2w 1)%w)(YkM live ni frontier)(Ymu tag ni frontier d bits)[](Yr2 p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_ & NR & OR) & _);change(w2n Yy)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yq by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yq by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold YsZ in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> & _)|(J & _)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(YcnC s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt & Ht).
pose proof(YeFI s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(YgQl s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & Pt & St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YbHf t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold YsZ;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End Qdmz.

Module QcVS.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import Qaas QabX QalM Qamk Qaml Qfu QahP Qk3 QkU Q8k.
Import Qam9 QalN.
Import Qdmz Qfp QTH.
Definition YdYy(r:table_instance)(slots:list(word 64))(key:word 64):=
let a:=table_arrays_at r in match slots with
| []=>YNU(Yv r)(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride r)key(Yas r)
| _::_=>YHk(Yv r)(array_order a)(YcT a)key(Yas r)
end.
Theorem YkCb {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let i:=Ybnv frontier slots in let ni:=Ybbi frontier slots in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>QkU.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
YEY s ns bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YdYy r slots key ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YqJ t r(pos+n2w 1)%w(Ya13 frontier slots)(YkM live ni i)(Ymu tag ni i d bits)(tl(tl slots))(Yr2 p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(YkB2 s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(YgPX s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
End QcVS.

Module QdmA.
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
Import alignment.
Import Parameters.
Import QT QU QN Qat Qay QaH QuL Qme Qfi.
Import QQ Qb6 QmE Qgn QY Qak Qfu Qad QgV.
Import QZ Qae QaF QaJ QaX Qav QaC QfZ QmG.
Import Qa7 Qbd QaY Qap Qdl Qik Qbc Qk9 Qgk.
Import Qds QkN Qid QlN QsR QuM Qea Qd0 QaI.
Import QnO QwW Qex QZa Qvx Qja Q1D QHa Q1g.
Import QgP QiL Q27 QIC Q2V Q4p QwH.
Import Q4q Q54 Q2i Q6L QwX Qr4 Qc9 Q8Y.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import Q4T Qabc Q3Z Qk3 Q66.
Import QvE Qac QDq QMh QX4 Q2H QahP Qaas QHy.
Import Q8k QkU Q0N QTH QFL QalN QabX QAu Qar.
Import Qa4 Qaec QGK QKv Qad1 QabT.
Import QOt QmM QsO Q2w QUH Qdk QcVS.
Import QUQ QNQ Qal6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YkCj {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let i:=Ybnv frontier slots in let ni:=Ybbi frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
YdYy r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
exists p,YqJ t r(pos+n2w 1)%w(Ya13 frontier slots)(YkM live ni i)(Ymu tag ni i d bits)(tl(tl slots))(Yr2 p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(YMv s ns live tag stored(n2w(size*8)))in Parts;change(YRa s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(Yawj s t Yka ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 ns T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEY s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:YqJ u r pos frontier live tag slots root).
{ apply(YIx s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YEY u ns bits live tag stored n leaf d side)by(change(YEY(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(YlN u ns)root d p n)by(change(insertion_parent live tag(YlN(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:Yc6 u key d=Some side)by(change(Yc6(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->Yc6 u key q=Yc6 u(stored leaf)q)by(change(forall q,w2n q<w2n d ->Yc6(Yl u)key q=Yc6(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
pose proof(YkCb u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YIx fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.

Theorem YkCa {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
YdYy r slots key ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->Yb4v t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:YqJ pre r pos frontier live tag slots root)by(exact(YIx s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(Yc0v pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
apply(YIx fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:YqJ pre r pos frontier live tag slots root)by(exact(YIx s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(YkCj pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p & Post).
exists p,d;apply(YIx fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
Qed.

Theorem YkCc {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
YdYy r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yb4v t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
apply(Ygsr last);[reflexivity|].
apply(YkCa st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(YIx s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact Room.
- exact Above.
- exact SR.
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QdmA.

Module QarG.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp QbT Qli Qbf.
Import QrC.
Import QaqM QdmA QcVS.
Theorem YgHL {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in
Ybb s hp r ->YbgH s r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yoi tab hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride r)key size ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(YaM t hp r /\YbgH t r) \/exists nodes order stop,Yo t stop /\aligned 3 stop /\
YaM t stop(relocated_row r hp nodes order) /\YbgH t(relocated_row r hp nodes order).
Proof.
intros a tab size Ready(pos & frontier & live & tag & root & Pos & Row)Heap Al Lim Q M T K V Run.
set(cap:=YcT a).
destruct(classical_dec(w2n frontier=cap))as[Full|Spare].
- exact(Yf4m s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Y9K frontier[]cap).
{ intros _;unfold YsZ in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,YcT in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct Q as(_ & KeyBound & SeparatedRanges).
destruct(YkCc s t r pos frontier live tag[]root value key ret Base An Pos Row Room SeparatedRanges ltac:(pose proof(w2n_lt hp);lia)M T V K Width Run)as[Old|(p & d & New)].
+ split.
* split;[exact(conj Base(conj Width(conj Step(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
* do 5 eexists;exact(conj Pos Old).
+ pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split.
* split;[exact(conj Base(conj Width(conj Step(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
* do 5 eexists;exact(conj P New).
Qed.

Theorem YgHM {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in
Ybb s hp r ->YbgH s r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yoi tab hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride r)key size ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaM t hp r \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp nodes order).
Proof.
intros a tab size Ready Fresh Ptr Align Limit Region Map T K V Run.
destruct(YgHL s t hp r key value ret
Ready Fresh Ptr Align Limit Region Map T K V Run)as[(Same & _)|(nodes & order & stop & Next & Aligned & Grown & _)].
- left;exact Same.
- right;exists nodes,order,stop;exact(conj Next(conj Aligned Grown)).
Qed.
End QarG.

Module Qau8.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qae QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbb Qcq Qbm QaG QarE QbW QR4 Qe0 QaT Qa9 Qa4.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Ql2 Qfu Qfp.
Import Qsz.
Import Qmy Qar4 QarG Qapo.
Theorem YkXC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(post:word 64->table_instance->Prop):
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
( (YaM t hp r /\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop /\ w2n hp<=w2n stop<=w2n Yy /\
post stop target /\Yv target=Yv r /\Yas target=Yas r /\YaM t stop target /\
Yak t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(YjU s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(Yoy s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same & SamePost)|(ns & ord & stop2 & Hp2 & _ & Grown & Post)].
- pose proof(YpT t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop(proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(YdUc s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(Ye3U s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.

Theorem YgZ6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(post:word 64->table_instance->Prop):
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
(forall stop,w2n hp<=w2n stop ->post stop r) ->
(YaM t hp r \/exists ns ord stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop /\ w2n hp<=w2n stop<=w2n Yy /\
post stop target /\Yv target=Yv r /\Yas target=Yas r /\YaM t stop target /\
Yak t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(YkXC s t bs pl rows n bo arr tx log builder msg fence first
o row r hp key value ret post Tables Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.
End Qau8.

Module Qaf3.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qae QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbb Qcq Qbm QaG QarE QbW QR4 Qe0 QaT Qa9 Qa4.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Ql2 Qfu Qfp.
Import Qsz.
Import QaqM Qar4 Qapo QarG Qau8 Qcd.
Definition Y5y hp r key:=let a:=table_arrays_at r in YaJ5(Yv r)(array_order a)(YcT a)key hp(Yas r).
Definition Ya4S {F}(first:bool)(s:state 64 F)hp r key:=
if first then Y5y hp r key else YbN3 s hp r key.
Definition Ycfc {F}(first:bool)(t:state 64 F)stop target key:=
if first then YbN3 t stop target key else True.
Theorem YgZZ {F}(first:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret:
let owns:=YR bs pl rows n bo arr tx log builder fence firstmsg in
Yak s bs pl rows n bo arr tx log builder msg fence firstmsg ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Ya4S first s hp r key ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop /\ w2n hp<=w2n stop<=w2n Yy /\
Ycfc first t stop target key /\Yv target=Yv r /\Yas target=Yas r /\YaM t stop target /\
Yak t bs pl rows n bo arr tx log builder msg fence firstmsg /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
apply(YgZ6 s t bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret(fun stop target=>Ycfc first t stop target key)Tables Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After & Align & Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+ exact(YgRQ s t hp r key(Word value)ret R H Al Limit Rel M T K V Run).
+ assert(Cases:YaM t hp r \/exists ns ord stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh & Q)].
- exact(YcwB s t hp r key(Word value)ret R H Al Limit Pos M T K V Run).
- exact(YgHM s t hp r key(Word value)ret(proj1 R)Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns & ord & stop & Hp & Ast & Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.
End Qaf3.

Module Qcrb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdV QaA Qbb QY QT QU QZ QaI QQ Qat QfY Qac QaG QN Qaq Qar QaO Qad Qbm QaT Qcd Qae.

Open Scope N_scope.

Import Qjc QbW Qmy Qaf3 Qbf Ql2 QeE.

Import Qg6.

Lemma Yg4X {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YcB s bs ->
Yo s hp ->Ybb s hp r ->
Yat owns r ->(forall q,YaM s hp q ->Yaj s bs 72(Yv q) ->Yat(YV q)r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcB t bs.
Proof.
intros owns(h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
(h0 & q & P0 & Slot & Row & Size)Ptr Ready Outside Peers M T K V Run.
unfold Yo in H,P0;rewrite Ptr in H,P0;injection H as <-;injection P0 as <-.
pose proof(YjU s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(Yoy s t hp ret M Ptr Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L & N & End).
rewrite(W bs 80 _ L N End(proj1(YeZ _ _)Outside bs 80 O));[exact Cell|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(YpT t hp stop q(proj1 Span)).
apply(Yed s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base & WidthQ & Stride & Rep) & _).
destruct(Ycu s hp _ _ _ _ Rep Base Stride b len Seg)as(L & N & End).
exact(W b len a L N End(proj1(YeZ _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YlBl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YcB s bs ->
List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcB t bs.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & r & post & Ef & ((_ & Cell) & _));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready & Away).
apply(Yg4X s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yv actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv(old++pre))(map Yv(post++warm))(Yv r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End Qcrb.

Module QTw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdV QaA Qbb QY QT QU QZ QaI QQ Qat QfY Qac QaG QN Qaq Qar QaO Qad Qbm QaT Qcd Qae.

Open Scope N_scope.

Import Qg6 Qcrb.

Theorem Y4G {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YcB s bs ->
List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->
evaluate(YdR(record_offset row)name,s)=(None,t) ->YcB t bs.
Proof.
intros G C Member M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t(record_offset row)name tx(Yv item)key(proj1 M)TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yv item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
apply(YmT fin t _ Exit).
exact(YlBl en fin bs pl rows n bo arr tx log builder msg fence first row _ key(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YmT s en _ Entry C)Member SlotE Me T K V Body).
Qed.
End QTw.

Module QNr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdV QaA Qbb QY QT QU QZ QaI QQ Qat QfY Qac QaG QN Qaq Qar QaO Qad Qbm QaT Qcd Qae.

Open Scope N_scope.

Import Qjc QbW Qmy Qaf3 Qbf Ql2 QeE.

Definition YV0 {F}(s:state 64 F)bs addr:=
exists hp item,Yo s hp /\Yaj s bs 72(Yv item) /\YaM s hp item /\Yas item=20 /\Y5y hp item addr.
Lemma YCK {F}(s t:state 64 F)bs addr:Yl t=Yl s ->YV0 s bs addr ->YV0 t bs addr.
Proof.
intros E(hp & item & H & S & Row & Size & Key);exists hp,item;split;[change(Yo(Yl t)hp);now rewrite E|].
split;[change(Yaj(Yl t)bs 72(Yv item));now rewrite E|exact(conj(YhL s t _ _ E Row)(conj Size Key))].
Qed.
Lemma YfY2 hp stop r key:w2n hp<=w2n stop ->Y5y hp r key ->Y5y stop r key.
Proof. intros G[Below|(Above & A & End)];[now left|right;repeat split;try assumption;lia]. Qed.
Lemma Yg4Y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YV0 s bs addr ->
Yo s hp ->Ybb s hp r ->
Yat owns r ->(forall q,YaM s hp q ->Yaj s bs 72(Yv q) ->Yat(YV q)r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YV0 t bs addr.
Proof.
intros owns(h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
(h0 & q & P0 & Slot & Row & Size & Pos)Ptr Ready Outside Peers M T K V Run.
unfold Yo in H,P0;rewrite Ptr in H,P0;injection H as <-;injection P0 as <-.
pose proof(YjU s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(Yoy s t hp ret M Ptr Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L & N & End).
rewrite(W bs 80 _ L N End(proj1(YeZ _ _)Outside bs 80 O));[exact Cell|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size(YfY2 hp stop q addr(proj1 Span)Pos))];apply(YpT t hp stop q(proj1 Span)).
apply(Yed s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base & WidthQ & Stride & Rep) & _).
destruct(Ycu s hp _ _ _ _ Rep Base Stride b len Seg)as(L & N & End).
exact(W b len a L N End(proj1(YeZ _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem Yhja {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YV0 s bs addr ->
List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YV0 t bs addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & r & post & Ef & ((_ & Cell) & _));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready & Away).
apply(Yg4Y s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yv actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv(old++pre))(map Yv(post++warm))(Yv r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End QNr.

Module QRr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdV QaA Qbb QY QT QU QZ QaI QQ Qat QfY Qac QaG QN Qaq Qar QaO Qad Qbm QaT Qcd Qae.

Open Scope N_scope.

Import QlY QNr Qgr Qaf3 QPs.

Theorem Yanh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->YV0 s bs key ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t.
Proof.
intros R Tables(hp & item & Ptr & Slot & Row & Size & Pos)M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yv item))
by(change(Yj(Yl en)bs 72=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YgZ8 en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaC item hp key(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YhL s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
eapply Ycd;[exact Exit|exact Rt].
Qed.
Theorem Yapz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YV0 s bs key ->
List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->
evaluate(YdR(record_offset row)name,s)=(None,t) ->YV0 t bs key.
Proof.
intros G C Member M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t(record_offset row)name tx(Yv item)key(proj1 M)TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yv item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
apply(YCK fin t _ _ Exit).
exact(Yhja en fin bs pl rows n bo arr tx log builder msg fence first key row _ key(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YCK s en _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End QRr.

Module Qarm.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz QPs Qcd QaA.
Import Qaf3 Qapo QaqM QAu.
Lemma Yb8T {F}(s t:state 64 F)hp r key:Yl t=Yl s ->YbN3 s hp r key ->YbN3 t hp r key.
Proof.
intros E[Rel|((pos & frontier & live & tag & root & Pos & Row) & Q)];[now left|right;split;[|exact Q]].
exists pos,frontier,live,tag,root;split;[exact Pos|exact(YIx s t _ _ _ _ _ _ _(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)Row)].
Qed.
Theorem Yi3z {F}(initial:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key item hp:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let owns:=YR bs pl rows n bo arr tx log builder fence first in
R s ->List.In row tx_rows ->Yaj s tx(record_offset row)(Yv item) ->
Yo s hp ->YaM s hp item ->
Ya4S initial s hp item key ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
R t /\ (exists stop target,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\Ycfc initial t stop target key /\Yv target=Yv item /\Yas target=Yas item /\YaM t stop target) /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:Ya4S initial en hp item key)by(destruct initial;[exact Rel|exact(Yb8T s en _ _ _ Entry Rel)]).
destruct(YgZZ initial en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YhL s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Post & Addr & Size & Done & Tables' & Keep).
split;[eapply Ycd;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yo(Yl t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(Yb8T fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(YhL fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(Yl t)addr=memory(Yl s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End Qarm.

Module QN1.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz QPs Qcd QaA.
Import QeE QYO Q39.
Import QrT.
Import Qwh.
Import QKh Qarm Qaf3.
Definition Y7S {F}(first:bool)(s:state 64 F)tx key:=
exists hp item,Yo s hp /\Yaj s tx 8(Yv item) /\YaM s hp item /\Yas item=20 /\Ya4S first s hp item key.
Lemma YJd {F}first(s t:state 64 F)tx key:Yl t=Yl s ->Y7S first s tx key ->Y7S first t tx key.
Proof.
intros E(hp & item & H & S & R & Size & Pos);exists hp,item;split;[change(Yo(Yl t)hp);now rewrite E|].
split;[change(Yaj(Yl t)tx 8(Yv item));now rewrite E|].
split;[exact(YhL s t _ _ E R)|split;[exact Size|destruct first;[exact Pos|exact(Yb8T s t _ _ _ E Pos)]]].
Qed.
Theorem Yang {F}(initial:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->Y7S initial s tx key ->
mapped s ->Ya s(strlit "addr")key ->evaluate(YdR 8 "addr",s)=(None,t) ->
R t /\(if initial then Y7S false t tx key else YXW t tx).
Proof.
intros R Tables(hp & item & H & Slot & Row & Width & Pos)M Key Run.
destruct(Yi3z initial s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key item hp Tables(or_introl eq_refl)Slot H Row
Pos M Key Run)as(Rt & (stop & target & Hp & Span & Post & Addr & Sz & Done) & Keep).
split;[exact Rt|].
assert(SlotT:Yaj t tx 8(Yv target)).
{
pose proof Tables as(h & old & fresh & warm & P & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in *;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.
End QN1.

Module QKX.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaA Qbb Qcq Qbn Qbf QaG Qaq Qar QaO Qad Qbm QaT Qae.

Open Scope N_scope.

Lemma Y0k {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as((Base & Width & Wide & Rep) & Sep).
destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB & Size & Limit).
assert(P:YR bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybp;right;right;right;right;right;auto. }
specialize(Sep _ _ b len P Seg);unfold YS in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.
End QKX.

Module QQ3.
Import Base.
Import words.
Import panSem.
Import QaA QY Qa9 QaG QaO Qar Qad Qbm QaT Qae.

Open Scope N_scope.

Theorem Yx9 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
exists hp row,Yo s hp /\w2n hp<=w2n Yy /\Yv row=tab /\
YaP s tx spec row /\Ybb s hp row /\
Yat(YR bs pl rows n bo arr tx log builder fence first)row.
Proof.
intros Layout Member Field.
pose proof Layout as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
destruct(Ybg s tx tx_rows fresh spec Tx Member)
as(pre & row & post & Rows & Binding).
pose proof Binding as((_ & Actual) & _ & _).
rewrite Field in Actual;injection Actual as Address.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
exists hp,row;split;[exact Ptr|split;[exact Hi|split;[now symmetry|]]].
exact(conj Binding(proj1 Group row Found)).
Qed.
End QQ3.

Module Qng.
Import Base.
Import panSem.
Import QY Qag Qar QaO Qcd Qad.

Definition YfH {F}(s:state 64 F)tx spec :=
exists hp row,Yo s hp /\
Yj s tx(record_offset spec)=Word(Yv row) /\YaM s hp row.

Lemma YAf {F}(s t:state 64 F)tx spec:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YfH s tx spec ->YfH t tx spec.
Proof.
intros Data Domain Endian(hp & row & Hp & Field & Linked).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Glob.
exists hp,row;split;[unfold Yo;now rewrite Glob|].
split;[unfold Yj in *;now rewrite Mem|exact(Yhs s t hp row Mem Domain Endian Linked)].
Qed.
End Qng.

Module QPV.
Import Base.
Import words.
Import panSem.
Import QaA QY Qjc QZ QaI QbW Qbf QaG QQ3 Qaq Qar QaO Qad Qng QaT QeE Qcd.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YSg {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp stop base bytes:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YR bs pl rows n bo arr tx log builder fence first base bytes ->
w2n base+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+bytes<=w2n a) ->
memory t a=memory s a) ->
(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall spec,List.In spec tx_rows ->YfH s tx spec ->YfH t tx spec).
Proof.
intros Tables Ptr Stop Span Owned Before Domain Byte Keep.
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & _ & TxFence & Fence & Msg & First & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;[|right];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact RecordCell|].
intros spec Member(cap & row & H & Slot & Linked).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first
spec(Yv row)Tables Member Slot)as(h & actual & Hp & _ & Address & _ & Actual & Apart).
assert(Eq:actual=row)by(exact(Ya6 s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(YpT t hp stop row Span).
apply(Yed s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low & Width & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents Low Wide b len Seg)as(_ & _ & Top).
specialize(Apart base bytes b len Owned Seg).
unfold YS in Apart;unfold YA in Cell;apply Keep;lia.
Qed.
End QPV.

Module Qeu.
Import Base.
Import words.
Import panSem.
Import QY Qar Qaz QaO QaT.

Open Scope N_scope.

Definition YbT {F}(s:state 64 F)tx:Prop:=
forall spec tab,List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
w2n tx+72<=w2n tab.

Lemma Yhg {F}(s t:state 64 F)tx:
YbT s tx ->
(forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
YbT t tx.
Proof.
intros Ordered Frame spec tab Member Field.
apply(Ordered spec tab Member);now rewrite <-(Frame spec Member).
Qed.

Lemma Yb1I {F}(s:state 64 F)bs tx spec selected:
YbT s tx ->List.In spec tx_rows ->w2n(YE bs)+64<=w2n tx ->
Yj s tx(record_offset spec)=Word(Yv selected) ->Yas selected<=52 ->
w2n(YE bs)+Yas selected+7<=w2n(Yv selected).
Proof.
intros Floor Member Before Field Width.
pose proof(Floor spec _ Member Field);lia.
Qed.
End Qeu.

Module Qvz.
Import Base.
Import words.
Import panSem.
Import QaA QY QZ QaI QPV QeR Qbf QaG Qaq Qar QaO Qad Qbo Qeu Qng QaT Qcd.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YrL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
R s ->YbS s bs tx ->YbT s tx ->
(forall spec,List.In spec tx_rows ->YfH s tx spec) ->
table_heap_frame s t hp stop ->
R t /\YbS t bs tx /\YbT t tx /\
(forall spec,List.In spec tx_rows ->YfH t tx spec).
Proof.
intros R Layout Indexes Floor Links Frame.
split;[exact(YHi s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Frame)|].
destruct Frame as[Ptr Next Align Span Block Tx Domain Byte Keep].
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
split.
- refine(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Indexes
Ptr Next(proj1 Span)Domain Byte _ _ _).
+ unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ intros base off q _ _ Q _ b len a Seg[Lo End].
destruct(proj1 Q)as(Min & Width & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents Min Wide b len Seg)as(_ & _ & Top).
apply Keep;lia.
- assert(Own:YR bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(YSg s t bs pl rows n bo arr tx log builder msg fence first
hp stop bs 80 Layout Ptr Next(proj1 Span)Own BsTx Domain Byte(fun a Lo _=>Keep a Lo))as(Cells & Rows).
split.
+ apply(Yhg s t tx Floor);intros spec Member;exact(Cells _(transaction_field_fits spec Member)).
+ intros spec Member;exact(Rows spec Member(Links spec Member)).
Qed.
End Qvz.

Module Q3B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao Qaq6 QJ Qbv QN Qam.

Local Definition move_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.

Local Definition Ykiw:=
Eval vm_compute in call_closure 5000[](Qdc.callees prologue).
Local Definition Ybwm f:=existsb(fun k=>bool_decide(f=k))Ykiw.

Local Example prologue_before_move_checked:
forallb(YaE move_site Ybwm)(functions guestAst)=true /\
reached_prefix_check move_site Ybwm
(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem YbiG {F}(en caller:state 64 F)site args:
code en=Yi ->reached prologue en site caller ->
YJ site(strlit "move_ether")args ->Yx caller=Yx en.
Proof.
intros Code Visit Called.
assert(Mark:move_site site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
destruct prologue_before_move_checked as(Closed & Prefix).
refine(reached_prefix_sound move_site Ybwm
(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue en
(fun s=>Yx s=Yx en)
(fun s t Same Prior=>eq_trans Same Prior)_ _ Closed prologue Prefix
en site caller Code(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
rewrite(Ydf _(@YbP F 3)p Pure u t outcome
(YN _ _ Code _ _ At)Run);exact Prior.
- intros p f args0 Pure Called0 u body ls rt outcome t At Prior(vs & Args & Lookup & Tick)Run Flow.
pose proof(YN _ _ Code _ _ At)as Cu;rewrite Cu in Lookup.
change(Yx t=Yx en).
rewrite(YbP 3 f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
exact Prior.
Qed.

Definition transfer_arguments:list(exp 64):=
[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));
Var Local(strlit "v")].

Local Definition YcYm(xs:list(exp 64)):bool:=
match xs with
| [panLang.Load One(Op asm.Add[Var Local s;Const so]);
panLang.Load One(Op asm.Add[Var Local t;Const to]);Var Local v] =>
bool_decide(s=strlit "msg")&&bool_decide(so=n2w 16)&&
bool_decide(t=strlit "msg")&&bool_decide(to=n2w 32)&&bool_decide(v=strlit "v")
| _=>false end.

Local Definition YebE(p:prog 64):bool:=
match p with Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "move_ether")&&negb(YcYm xs)
|_=>false end.

Local Example move_operands_checked:
forallb(YaE YebE Ybwm)(functions guestAst)=true /\
excludes_site YebE Ybwm prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Ybwn {F}(en s:state 64 F)site args:
code en=Yi ->reached prologue en site s ->YJ site(strlit "move_ether")args ->
args=transfer_arguments.
Proof.
intros Code Visit Called.
pose proof(YaT _ _(proj1 move_operands_checked)_ _ _ _ Code
(proj2 move_operands_checked)Visit)as Valid.
assert(Operands:YcYm args=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];
cbn[YebE]in Valid;
rewrite(proj2(bool_decide_spec(strlit "move_ether"=strlit "move_ether"))eq_refl)in Valid;
now apply Bool.negb_false_iff in Valid. }
unfold YcYm in Operands.
repeat match type of Operands with
| context[match ?x with _=>_ end] =>
first[is_var x;destruct x;try discriminate Operands|fail 1]
end;try discriminate Operands.
cbn[YcYm]in Operands;repeat rewrite Bool.andb_true_iff in Operands.
destruct Operands as((((A & B)& C)& D)& E).
apply bool_decide_spec in A,B,C,D,E;subst;reflexivity.
Qed.

Import Qak Qbi Qch QbG Q8m.

Local Definition YbMw:=
match prologue with Seq _(Dec _ _ _ p)=>p|_=>panLang.Skip end.

Local Example prologue_message_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya7(strlit "ev")112)YbMw).
Proof. reflexivity. Qed.

Local Definition Ybrb(p:prog 64):bool:=
match p with Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "move_ether")&&YcYm xs
|_=>false end.

Local Definition YbuO(p:prog 64):bool:=
match p with Seq a b=>Ybrb a&&negb(Ybrb b)|_=>false end.

Local Example prologue_move_parent_checked:
forallb(YqF Ybrb(fun _=>false))(functions guestAst)=true /\
forallb(YaE(YhI Ybrb YbuO)(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI Ybrb YbuO)(fun _=>true)YbMw=true /\
Ybrb YbMw=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example prologue_move_msg_checked:
forallb(YaE YbuO Ybwm)(functions guestAst)=true /\
scoped_slot(strlit "msg")YbuO Ybwm YbMw=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma Yks4 {F}(en s:state 64 F)site:
code en=Yi ->reached YbMw en site s ->Ybrb site=true ->
exists p,reached YbMw en p s /\YbuO p=true.
Proof.
intros Code Visit Mark.
destruct prologue_move_parent_checked as(Decl & Parents & Root & Off).
destruct(Ygb Ybrb YbuO(fun _=>false)Decl Parents
YbMw en s site Code Root Off Visit Mark)
as(p & u & Path & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[YbuO]in Good;apply andb_true_iff in Good as(Left & Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold YbuO;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Theorem YbMy {F}(en caller:state 64 F)site args msg:
code en=Yi ->reached prologue en site caller ->
YJ site(strlit "move_ether")args ->
eval en(Ya7(strlit "ev")112)=Some(ValWord msg) ->
Ya caller(strlit "msg")msg.
Proof.
intros Code Visit Called Value.
pose proof(Ybwn en caller site args Code Visit Called)as ->.
assert(Mark:move_site site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
assert(Exact:Ybrb site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
destruct prologue_before_move_checked as(Closed & _).
rewrite prologue_message_shape in Visit.
destruct(Ya5 _ _ _ _ Visit)as[(<- & _)|(q & middle & Edge & Within)];[discriminate Mark|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & First)].
{ pose proof(YaT move_site Ybwm Closed panLang.Skip en site caller Code eq_refl Within)as NotMove.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(Ya5 _ _ _ _ Within)as[(<- & _)|(p & entry & Bind & After)];[discriminate Mark|].
inversion Bind;subst.
match goal with Eq:eval en(Ya7 _ _)=Some _ |- _=>rewrite Value in Eq;injection Eq as <- end.
assert(Entry:code(set_var(strlit "msg")(ValWord msg)en)=Yi)by exact Code.
destruct(Yks4 _ caller site Entry After Exact)as(p0 & AtParent & Parent).
unfold Ya.
rewrite(YbkF(strlit "msg")YbuO Ybwm
(proj1 prologue_move_msg_checked)YbMw(proj2 prologue_move_msg_checked)
_ caller p0 Entry AtParent Parent).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Q3B.

Module QdmB.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qac QJ Qaa QN.

Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).
Local Abbreviation get_body := (Yh guestFn_get_account).
Local Abbreviation optional_body := (Yh guestFn_get_account_optional).

Local Example read_declarations:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(get_body,One)) /\
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;split;reflexivity. Qed.









Local Opaque Yi.
End QdmB.

Module QJz.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QT QU Qbg QQ Qab QdW Q3B QfY Qag Qao QJ Qbf QaG QN Qad QdmB Qae.

Open Scope N_scope.

Theorem Yz3 {F}(en enter:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yx enter=Yx en ->memaddrs enter=memaddrs en ->be enter=be en ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
Yak enter bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte Tables.
assert(G:globals enter=globals en)by exact(f_equal snd Data).
assert(Mem:memory enter=memory en)by exact(f_equal fst Data).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Hi & _).
refine(YTM en enter bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Ptr _ Al(conj(N.le_refl _)Hi)_ _ Domain Byte _).
- unfold Yo;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;now rewrite Mem.
Qed.
End QJz.

Module Qbjx.
Import Base.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qax Qbg QQ Qab Qag Qaf Qao Qaq6 QJ Qbv Qaa QN.

Section FramedPrefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).

Hypothesis transfer:
forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis mapped_start:mapped start.

Theorem YavQ mark allow leaf callee p s target t:
(forall q,leaf q=true ->YdX root start P q) ->
(forall q f args,callee f=true ->YJ q f args ->YcC root start P q f args) ->
forallb(YaE mark allow)(functions guestAst)=true ->
reached_prefix_check mark allow leaf callee p=true ->
reached root start p s ->P s ->reached p s target t ->mark target=true ->P t.
Proof.
intros Leaves Calls Closed Prefix Path Before Within Mark.
set(Lift:=fun y:state 64 F=>exists x,P x /\memaddrs x=memaddrs start /\
be x=be start /\Yx y=Yx x).
assert(Same:forall u v,Yx v=Yx u ->Lift u ->Lift v).
{ intros u v Data(x & Px & Mem & Byte & Eq);exists x;exact(conj Px(conj Mem(conj Byte(eq_trans Data Eq)))). }
assert(AtMapped:forall q u,reached root start q u ->memaddrs u=memaddrs start).
{ intros q u At;rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity. }
assert(Supply:forall q u,reached root start q u ->Lift u ->P u).
{ intros q u At(x & Px & Mem & Byte & Data).
exact(transfer x u Data(eq_trans(AtMapped q u At)(eq_sym Mem))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Px). }
assert(Ready:forall q u,reached root start q u ->P u ->Lift u).
{ intros q u At Pu;exists u.
exact(conj Pu(conj(AtMapped q u At)(conj(reached_byte_order _ _ _ _ At)eq_refl))). }
assert(Returned:forall q(entry v:state 64 F)r,mapped entry ->be entry=be start ->
P v ->evaluate(q,entry)=(r,v) ->Lift v).
{ intros q entry v r Me B Pv Run.
pose proof(YP _ _ _ _ Run Me)as Mv.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
exists v;split;[exact Pv|split;[rewrite(proj2 Mv),(proj2 mapped_start);reflexivity|]].
exact(conj(eq_trans Byte B)eq_refl). }
apply(Supply target t(Yn _ _ _ _ _ _ Path Within)).
refine(reached_prefix_sound mark allow leaf callee root start Lift Same _ _ Closed p Prefix
s target t(YN _ _(proj1 mapped_start)_ _ Path)Path(Ready p s Path Before)Within Mark).
- intros q Ok u r v At Earlier Run End.
assert(Pv:P v)by exact(Leaves q Ok u r v At(Supply q u At Earlier)Run End).
pose proof(path_mapped _ _ _ _ mapped_start At)as Mu.
exact(Returned q u v r Mu(reached_byte_order _ _ _ _ At)Pv Run).
- intros q f args Ok Here u body ls rt r v At Earlier Entry Run End.
assert(Pv:P v)by exact(Calls q f args Ok Here u body ls rt r v At(Supply q u At Earlier)Entry Run End).
pose proof(path_mapped _ _ _ _ mapped_start At)as Mu.
exact(Returned body(set_locals ls(dec_clock u))v r Mu(reached_byte_order _ _ _ _ At)Pv Run).
Qed.
End FramedPrefix.
End Qbjx.

Module Q4K.
Import Base Classical.
Import words.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe QT Qax Qbjx QQ Qdc QJz Qag Qaf Qao Qaq6 QJ Qbv QaG QN.

Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).

Definition YakY(p:prog 64):bool:=
match p with DecCall k One f[Var Local addr]_=>
bool_decide(k=strlit "r")&&bool_decide(f=strlit "get_account")&&bool_decide(addr=strlit "recipient")
|_=>false end.

Definition Yk6C(p:prog 64):bool:=
match p with Call(Some(None,None))f[Var Local addr;Var Local account]=>
bool_decide(f=strlit "modify_state_commit")&&bool_decide(addr=strlit "sender")&&bool_decide(account=strlit "s")
|_=>false end.

Definition Yaia(p:prog 64):bool:=Yk6C p||YakY p.

Definition Yc8Q(p:prog 64):bool:=
match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>
bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb")
|_=>false end.

Definition transfer_writer f:=
bool_decide(f=strlit "get_account")||bool_decide(f=strlit "acct_copy")||
bool_decide(f=strlit "modify_state_commit").

Local Definition YjJz:=
Eval vm_compute in call_closure 5000[](Qdc.callees move_body).
Local Definition YeKd f:=existsb(fun k=>bool_decide(k=f))YjJz.
Local Definition YeKi:=arithmetic_reader 10.
Local Definition YeKg p:=arithmetic_read_only YeKi p||Yc8Q p.
Local Definition YeKk f:=YeKi f||transfer_writer f.

Local Example recipient_prefix_checked:
forallb(YaE Yaia YeKd)(functions guestAst)=true /\
reached_prefix_check Yaia YeKd YeKg YeKk move_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque arithmetic_reader arithmetic_read_only Yi evaluate.

Theorem YaZs {F}(en caller:state 64 F)site(R:state 64 F->Prop):
mapped en ->R en ->
(forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) ->
(forall p,Yc8Q p=true ->YdX move_body en R p) ->
(forall p f args,transfer_writer f=true ->YJ p f args ->YcC move_body en R p f args) ->
reached move_body en site caller ->Yaia site=true ->R caller.
Proof.
intros Map Init Same Store Call Visit Mark.
destruct recipient_prefix_checked as(Closed & Prefix).
refine(YavQ move_body en R Same Map Yaia YeKd
YeKg YeKk move_body en site caller _ _ Closed Prefix(reached_root _ _)Init Visit Mark).
- intros p Checked;unfold YeKg in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Store p Write)].
intros s r t At Prior Run Flow.
pose proof(YN _ _(proj1 Map)_ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same s t
(Ydf YeKi(@YbP F 10)p Read s t r Code Run)
Domain Byte Prior).
- intros p f args Checked Here;unfold YeKk in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Call p f args Write Here)].
intros s body ls rt r t At Prior(vs & Args & Lookup & Tick)Run Flow.
pose proof(YN _ _(proj1 Map)_ _ At)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
change(arithmetic_reader 10 f=true)in Read.
pose proof(@YbP F 10 f Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)as Data.
change(Yx t=Yx s)in Data.
change(memaddrs t=memaddrs s)in Domain;change(be t=be s)in Byte.
exact(Same s t Data Domain Byte Prior).
Qed.
End Q4K.

Module QLN.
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
Import QQ QG QfE QMi QiB QaN QbO QcA Qdw Qaw Qf9 Qax Qaa QJ Qaf Qao QcS Qbi Qjv Qau Qaj QN.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Ya0j {F}(s t:state 64 F)observe p:
mapped s ->base_addr s=n2w sourceBase ->
forallb(YaE observe QiB.writer_family)(functions guestAst)=true ->
forallb(YaE observe Yjl)(functions guestAst)=true ->
observe QG.entry_call=false ->observe(Seq Yf2 YpC)=false ->
excludes_site observe Yjl Yf2=true ->
observe p=true ->reached QG.entry_call s p t ->Yf4 t.
Proof.
intros Map Base Writers Init Entry Main FirstInit Check At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(body & en & First & Tail)];[congruence|].
inversion First;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
destruct E as(vs & Args & Lookup & _);unfold lookup_code in Lookup;
rewrite(proj1 Map),entry_declaration in Lookup;
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p t)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(body & en & Edge & Within)];[congruence|].
inversion Edge;subst.
- pose proof(YaT observe Yjl Init Yf2(set_locals ls(dec_clock s))
p t(proj1 Map)FirstInit Within)as No.
congruence.
- lazymatch goal with Boot:evaluate(Yf2,?st)=(None,?ready)|-_=>
pose proof(Yyi st ready Map Base Boot)
as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Boot)as(_ & _ & _ & _ & BaseReady & _);
assert(H:Yf4 ready)by exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align))));
assert(Code:code ready=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Boot)(proj1 Map));
assert(B:base_addr ready=n2w sourceBase)by exact(eq_trans BaseReady Base);
assert(Rel:YWD YpC ready 0)by
(apply(Yal0 YpC ready Code post_init_marks);
intros lower Sites k sh tail u Visit Low;
exact(YakR YpC ready lower Code B Sites H
post_init_heap_frame _ u Visit eq_refl Low));
exact(Yarf YpC ready 0 Code B Rel observe Writers H
post_init_heap_frame p t Within Check(N.le_0_l _))end.
Qed.

Local Definition allocation_mark(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.

Local Example allocation_writers_closed:
forallb(YaE allocation_mark QiB.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example allocation_init_closed:
forallb(YaE allocation_mark Yjl)(functions guestAst)=true /\
excludes_site allocation_mark Yjl Yf2=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Transparent Yi.
Theorem YaBO input ctxt initial k key sh args tail s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)(DecCall key sh(strlit "alloc")args tail)s ->
Yf4 s.
Proof.
intros Decls Visit.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
exact(Ya0j start s allocation_mark(DecCall key sh(strlit "alloc")args tail)Map
(Qau.Yad _ _ _ Decls)allocation_writers_closed
(proj1 allocation_init_closed)eq_refl eq_refl(proj2 allocation_init_closed)eq_refl Visit).
Qed.
End QLN.

Module QaQn.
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
Import QfZ QaB QbL Qad QLN QcA Qae Qdw QU QT QN QJ Qao Qaf QaaY QaX QaC QaJ QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition Ydgc:=Yh guestFn_acct_copy.
Local Definition Yf1a:=Seq
(copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56)))
(panLang.Return(Var Local(strlit "b"))).
Local Example account_copy_alloc:
Ydgc=DecCall(strlit "b")One(strlit "alloc")[Const(n2w 56)]Yf1a.
Proof. reflexivity. Qed.

Local Example account_copy_decl:
FLOOKUP Yi(strlit "acct_copy")=
Some([(strlit "a",One)],(Ydgc,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Theorem YkPh {F}(s t:state 64 F)ret a:
code s=Yi ->Yf4 s ->scratchStart<=w2n a ->
evaluate(Ydgc,s)=(Some(panSem.Return ret),t) ->
exists base,ret=ValWord base /\w2n base+56<=scratchStart /\memory t a=memory s a.
Proof.
intros Code(hp & Ptr & _ & Upper & _)Above Run.
rewrite account_copy_alloc in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(vs & body & ls & rt & value & z & finish & Args & Lookup & Alloc & Tail & ->).
injection Args as <-.
rewrite Code in Lookup.
destruct(YdY _ _ _ _ _ _ _ _ Yet Lookup)as(n & Eq & Narg & ->).
injection Eq as <-.
destruct(YdK(set_locals ls(dec_clock s))z(n2w 56)value Code Narg Alloc)
as(base & Base & Room & Fit & -> & Same & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as <-.
specialize(Room Upper).
change(w2n hp+56<=w2n(Yaa hp(n2w 56)))in Room.
change(w2n(Yaa hp(n2w 56))<=scratchStart)in Fit.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(YaB(copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))) (panLang.Return(Var Local(strlit "b")))en finish ret eq_refl Tail)as(u & Write & Return).
assert(Ce:code en=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Code).
assert(Destination:Ya en(strlit "b")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(QfZ.copy_call_range en u(Var Local(strlit "b"))(Var Local(strlit "a"))
(Const(n2w 56))hp 56 Ce Destination eq_refl ltac:(vm_compute;reflexivity)
ltac:(unfold scratchStart in Fit;change(dimword 64)with 18446744073709551616;lia)Write)
as(Lu & Keep).
assert(Returned:Ya u(strlit "b")hp)by(unfold Ya;rewrite Lu;exact Destination).
rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return;rewrite Returned in Return.
destruct(_<=?_)in Return;[injection Return as <- <-|discriminate Return].
exists hp;split;[reflexivity|split;[lia|]].
change(memory u a=memory s a);rewrite Keep by(right;lia).
change(memory z a=memory s a);rewrite Same;reflexivity.
Qed.

Theorem YjbD input ctxt initial k site s args body ls rt ret t a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site s ->
YJ site(strlit "acct_copy")args ->code s=Yi ->
QJ.entry_call s(strlit "acct_copy")args body ls rt ->
scratchStart<=w2n a ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists base,ret=ValWord base /\w2n base+56<=scratchStart /\memory t a=memory s a.
Proof.
intros Decls Visit Called Code Entry Above Run.
pose proof Entry as(vs & Values & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code,account_copy_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(CallEdge:child_run site s Ydgc(set_locals ls(dec_clock s))).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit CallEdge)as Actual.
rewrite account_copy_alloc in Actual.
pose proof(YaBO input ctxt initial k(strlit "b")One[Const(n2w 56)]
Yf1a(set_locals ls(dec_clock s))Decls Actual)as Heap.
exact(YkPh(set_locals ls(dec_clock s))t ret a Code Heap Above Run).
Qed.

Import lemmas.
Import list.

Import Qbs Qav QdS QaaY QZ Qeq Qac.

Definition YaqB key:prog 64:=
Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")).

Theorem YbAH {F}(s t:state 64 F)key hp v a:
Ya s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->
shape_of v=Comb[One;One;One;One] ->
w2n hp+56<=scratchStart ->scratchStart<=w2n a ->
evaluate(YaqB key,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Above Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(Ybc s key hp(n2w 8)Ptr). }
assert(Narrow:w2n hp+56<dimword 64).
{ unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Offset:w2n dst=w2n hp+8)by(apply Yq;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->
8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as <-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(YKr _(Var Local(strlit "nb"))s t None dst 32
Address ltac:(lia)Width Run)as(_ & Keep).
apply Keep;right;lia.
Qed.

Definition Y7w key:prog 64:=
panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key].

Theorem YdAD input ctxt initial k key s t a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)(Y7w key)s ->
code s=Yi ->scratchStart<=w2n a ->
evaluate(Y7w key,s)=(None,t) ->
exists base,Ya t key base /\w2n base+56<=scratchStart /\memory t a=memory s a.
Proof.
intros Decls Visit Code Above Run.
destruct(YcW s t(Some key)(strlit "acct_copy")[Var Local key]Run)
as(body & ls & rt & value & out & Entry & Body & Frame & Bind).
destruct(YjbD input ctxt initial k(Y7w key)s
[Var Local key]body ls rt value out a Decls Visit(conj eq_refl eq_refl)Code Entry Above Body)
as(base & -> & Fit & Keep).
exists base;split.
- unfold Ya;rewrite Bind;cbn[YCU];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact Fit|change(memory(Yl t)a=memory s a);rewrite Frame;exact Keep].
Qed.
End QaQn.

Module QawJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa6G.
Import QQk Qav4 QaB QT QU QZ QQ QdS Qab Qac QJ Qbs Qbf QaG QN Qad Qbo Qam Qae.

Open Scope N_scope.

Local Example copy_decl:
FLOOKUP Yi(strlit "acct_copy")=
Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem Yagt {F}(s t:state 64 F)key hp:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->
let next:=Yaa hp(n2w 56)in
Ya t key hp /\w2n hp+56<=w2n next /\globals t=globals s |+(strlit "heap_ptr",ValWord next) /\table_heap_frame s t hp next /\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Ptr Align Limit Run next.
destruct(YcW s t(Some key)(strlit "acct_copy")[Var Local key]Run)
as(body & ls & rt & value & out & (vs & Args & Lookup & Tick) & Body & Frame & Bind).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)copy_decl Lookup)as ->.
destruct(Yaur(set_locals ls(dec_clock s))out hp value Map Ptr Limit Body)
as(-> & Span & G & Keep).
change(w2n hp+56<=w2n next<=w2n Yy)in Span.
assert(NextAlign:aligned 3 next).
{ apply aligned_iff in Align;apply aligned_iff.
change(w2n hp mod 8=0)in Align.
unfold next;change 56 with(8*7);rewrite YbTD by
(try exact Align;change(w2n Yy)with 2952790016 in Limit;
change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Gout:globals t=globals s |+(strlit "heap_ptr",ValWord next)).
{ change(globals(Yl t)=globals s |+(strlit "heap_ptr",ValWord next));rewrite Frame;exact G. }
split.
- unfold Ya;rewrite Bind;cbn[YCU];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact(proj1 Span)|split;[exact Gout|]].
split;[|intros a High;change(memory(Yl t)a=memory s a);rewrite Frame;apply Keep;right;change(w2n Yy<=w2n a)in High;lia].
constructor.
+ exact Ptr.
+ unfold Yo;rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+ exact NextAlign.
+ lia.
+ rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+ exact Domain.
+ exact Byte.
+ intros a End;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Keep a(or_introl End)).
Qed.

Theorem Ygkm {F}(s t:state 64 F)key hp:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->
let next:=Yaa hp(n2w 56)in
Ya t key hp /\w2n hp+56<=w2n next /\table_heap_frame s t hp next.
Proof.
intros Map Ptr Al Hi Run;destruct(Yagt s t key hp Map Ptr Al Hi Run)as(A & B & _ & Fr & _);auto.
Qed.

Theorem YbWz {F}(s t:state 64 F)key hp v:
Ya s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->
shape_of v=Comb[One;One;One;One] ->w2n hp+56<dimword 64 ->
evaluate(Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(Ybc s key hp(n2w 8)Ptr). }
assert(Offset:w2n dst=w2n hp+8)by(apply Yq;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->
8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as <-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(YKr _(Var Local(strlit "nb"))s t None dst 32
Address ltac:(lia)Width Run)as(G & Keep).
split;[exact G|intros a End;apply Keep;left;lia].
Qed.
End QawJ.

Module Qbm0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qax Qbi Qbz Qdc Qaf QJ QN.

Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).

Definition Yd2y:prog 64:=
Store(Op asm.Add[Var Local(strlit "s");Const(n2w 8)])(Var Local(strlit "nb")).
Definition Yffj:prog 64:=
panLang.Call(Some(Some(Local,strlit "s"),None))(strlit "acct_copy")[Var Local(strlit "s")].
Local Definition quad:=Comb[One;One;One;One].
Local Definition Yc8P:list(exp 64):=
[panLang.Load quad(Op asm.Add[Var Local(strlit "s");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition sender_check:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0)))
(Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition Yd9J:=
match move_body with DecCall _ _ _ _(DecCall _ _ _ _
(Seq _(Seq _(DecCall _ _ _ _(Seq _ tail)))))=>tail|_=>panLang.Skip end.
Local Definition store_tail:=Seq Yd2y Yd9J.
Local Definition Yhd0:=DecCall(strlit "nb")quad(strlit "u256_sub")Yc8P store_tail.
Definition YbaB:=Seq Yffj Yhd0.
Local Definition YfBQ:=Seq sender_check YbaB.
Local Definition Ygh1:=DecCall(strlit "lt")One(strlit "u256_lt")Yc8P YfBQ.

Local Example transfer_store_shape:
move_body=DecCall(strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]Ygh1.
Proof. reflexivity. Qed.

Definition YbaA(p:prog 64):bool:=
match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>
bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb")
|_=>false end.

Local Definition YkdG:=Eval vm_compute in
call_closure 5000[](map strlit["get_account";"u256_lt";"acct_copy";"u256_sub";"modify_state_commit";
"u256_add"]).
Local Definition prefix_call f:=existsb(fun k=>bool_decide(k=f))YkdG.
Local Example store_exclusion:
forallb(YaE YbaA prefix_call)(functions guestAst)=true /\
excludes_site YbaA prefix_call Yd9J=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi.

Local Lemma Yfd8 {F} key sh f args tail(en st:state 64 F)p:
code en=Yi ->prefix_call f=true ->
YbaA(DecCall key sh f args tail)=false ->
reached(DecCall key sh f args tail)en p st ->YbaA p=true ->
exists body ls rt v mid,
QJ.entry_call en f args body ls rt /\
evaluate(body,set_locals ls(dec_clock en))=(Some(panSem.Return v),mid) /\shape_of v=sh /\
child_run(DecCall key sh f args tail)en tail(set_var key v(set_locals(locals en)mid)) /\
reached tail(set_var key v(set_locals(locals en)mid))p st.
Proof.
intros Code Allowed Off Visit Mark.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeh _ _(proj1 store_exclusion)_ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(YaT _ _(proj1 store_exclusion)body(set_locals ls(dec_clock en))_ _ Code Safe Rest)as No.
congruence.
- do 5 eexists;repeat first[eassumption|reflexivity|split].
Qed.

Local Lemma YhhH {F} first tail(en st:state 64 F)p:
code en=Yi ->YbaA(Seq first tail)=false ->
excludes_site YbaA prefix_call first=true ->
reached(Seq first tail)en p st ->YbaA p=true ->
exists u,evaluate(first,en)=(None,u) /\reached tail u p st.
Proof.
intros Code Off Before Visit Mark.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)];[congruence|].
inversion Step;subst.
- pose proof(YaT _ _(proj1 store_exclusion)_ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.

Local Lemma YkrR {F}(en st:state 64 F)p:
code en=Yi ->reached store_tail en p st ->YbaA p=true ->p=Yd2y /\st=en.
Proof.
intros Code Visit Mark.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)].
- assert(Off:YbaA store_tail=false)by reflexivity;congruence.
- inversion Step;subst.
+ destruct(Ya5 _ _ _ _ Rest)as[(<- & <-)|(? & ? & Edge & _)];[auto|inversion Edge].
+ pose proof(YaT _ _(proj1 store_exclusion)Yd9J entered _ _
(Ye5 _ _ _ _ Code Step)(proj2 store_exclusion)Rest)as No.
exfalso;congruence.
Qed.

Theorem YlBG {F}(en st:state 64 F)p:
code en=Yi ->reached move_body en p st ->YbaA p=true ->
exists pre copied body ls rt value fin,
reached move_body en YbaB pre /\
evaluate(Yffj,pre)=(None,copied) /\
QJ.entry_call copied(strlit "u256_sub")Yc8P body ls rt /\
evaluate(body,set_locals ls(dec_clock copied))=(Some(panSem.Return value),fin) /\
shape_of value=quad /\p=Yd2y /\
st=set_var(strlit "nb")value(set_locals(locals copied)fin).
Proof.
intros Code Visit Mark;rewrite transfer_store_shape in Visit.
destruct(Yfd8(strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]
Ygh1 en st p Code eq_refl eq_refl Visit Mark)
as(g & gl & gt & account & r1 & A1 & Get & _ & S1 & V1).
lazymatch type of V1 with reached _ ?s _ _=>set(b1:=s)in * end.
assert(C1:code b1=Yi)by exact(Ye5 _ _ _ _ Code S1).
destruct(Yfd8(strlit "lt")One(strlit "u256_lt")Yc8P
YfBQ b1 st p C1 eq_refl eq_refl V1 Mark)
as(ltb & ltl & ltt & flag & r2 & A2 & Less & _ & S2 & V2).
lazymatch type of V2 with reached _ ?s _ _=>set(b2:=s)in * end.
assert(C2:code b2=Yi)by exact(Ye5 _ _ _ _ C1 S2).
destruct(YhhH sender_check YbaB b2 st p C2 eq_refl eq_refl V2 Mark)
as(pre & Check & Tail).
assert(Cpre:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Check)C2).
destruct(YhhH Yffj Yhd0 pre st p Cpre eq_refl eq_refl Tail Mark)
as(copied & Copy & Sub).
assert(Ccopied:code copied=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cpre).
destruct(Yfd8(strlit "nb")quad(strlit "u256_sub")Yc8P store_tail
copied st p Ccopied eq_refl eq_refl Sub Mark)
as(body & ls & rt & value & fin & Entry & Run & Shape & S3 & V3).
lazymatch type of V3 with reached _ ?s _ _=>set(b3:=s)in * end.
assert(C3:code b3=Yi)by exact(Ye5 _ _ _ _ Ccopied S3).
destruct(YkrR b3 st p C3 V3 Mark)as(Place & State).
exists pre,copied,body,ls,rt,value,fin;split.
- rewrite transfer_store_shape.
exact(reached_child _ _ _ _ _ _
(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)S1)S2)
(seq_right_run _ _ _ _ Check)).
- repeat first[assumption|split].
Qed.
End Qbm0.

Module Qbm1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaQn.
Import Qbe QT QU Qax Qbjx QaV Qbr QQ Qdc Qab QJz Qag Qaf Qao Qaq6 QJ Qbv Q4K Qbf QaG QN Qad Qbo QawJ Qbm0 Qae.

Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).
Local Definition Ya2k(p:prog 64):=
match p with Seq(panLang.Call _ f _) (DecCall _ _ g _ _)=>
bool_decide(f=strlit "acct_copy")&&bool_decide(g=strlit "u256_sub")
|_=>false end.
Local Definition callees:=Eval vm_compute in call_closure 5000[](Qdc.callees move_body).
Local Definition called f:=existsb(fun k=>bool_decide(k=f))callees.
Local Definition is_get f:=bool_decide(f=strlit "get_account").
Local Definition YfSp f:=arithmetic_reader 10 f||is_get f.
Local Definition YfSv p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example before_copy_checked:
forallb(YaE Ya2k called)(functions guestAst)=true /\
reached_prefix_check Ya2k called YfSv YfSp move_body=true /\
Ya2k YbaB=true /\arithmetic_reader 10(strlit "u256_sub")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.

Theorem Ya0V {F}(en pre:state 64 F)(R:state 64 F->Prop):
mapped en ->R en ->
(forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) ->
(forall p args,YJ p(strlit "get_account")args ->
YcC move_body en R p(strlit "get_account")args) ->
reached move_body en YbaB pre ->R pre.
Proof.
intros Map Ready Same Read At.
destruct before_copy_checked as(Closed & Check & Mark & _).
refine(YavQ move_body en R Same Map Ya2k called YfSv YfSp
move_body en YbaB pre _ _ Closed Check(reached_root _ _)Ready At Mark).
- intros p Good s r t Visit Tables Run _.
change(arithmetic_read_only(arithmetic_reader 10)p=true)in Good.
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same s t
(Ydf _(@YbP F 10)p Good s t r Code Run)
Domain Byte Tables).
- intros p f args Good Here;apply orb_true_iff in Good as[Pure|Get].
+ intros s body ls rt r t Visit Tables(vs & Args & Lookup & Tick)Run _.
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same s t
(@YbP F 10 f Pure vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)
Domain Byte Tables).
+ unfold is_get in Get;apply bool_decide_spec in Get;subst f;exact(Read p args Here).
Qed.




Theorem YaZq {F}(en s t:state 64 F)p outcome:
mapped en ->
(forall pre,reached move_body en YbaB pre ->
exists hp,Yo pre hp /\alignment.aligned 3 hp /\w2n hp<=w2n Yy) ->
Yc8Q p=true ->reached move_body en p s ->
evaluate(p,s)=(outcome,t) ->YaU outcome ->
exists pre hp,reached move_body en YbaB pre /\
globals t=globals pre |+(strlit "heap_ptr",ValWord(Yaa hp(n2w 56))) /\(forall a,scratchStart<=w2n a ->memory t a=memory pre a) /\table_heap_frame pre t hp(Yaa hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow.
change(YbaA p=true)in Mark.
destruct(YlBG en s p(proj1 Map)Site Mark)
as(pre & copied & body & ls & rt & value & finish & Entry & Copy & Arg & Sub & Shape & -> & Eq).
destruct(Heap pre Entry)as(hp & Ptr & Align & Hi).
pose proof(path_mapped _ _ _ _ Map Entry)as Mp.
destruct(Yagt pre copied(strlit "s")hp Mp Ptr Align Hi Copy)
as(Bound & Fit & Gcopy & Frame & CopyHigh).
destruct Frame as[_ Next Al Span Block Tx Dom Byte Older].
destruct Arg as(vs & Expr & Lookup & Tick).
pose proof(evaluate_code_invariant _ _ _ _ Copy)as Code;rewrite(proj1 Mp)in Code;rewrite Code in Lookup.
pose proof(@YbP F 10(strlit "u256_sub")(proj2(proj2(proj2 before_copy_checked)))
vs body ls rt Lookup(set_locals ls(dec_clock copied))finish _ Code Sub)as Pure.
assert(Ps:Ya s(strlit "s")hp).
{ unfold Ya in *;rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Vs:FLOOKUP(locals s)(strlit "nb")=Some value).
{ rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Normal:outcome=None).
{ unfold Yd2y in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[addr]| |]|]in Run;try solve[injection Run as <- _;contradiction].
destruct(eval s _)as[v|]in Run;[|injection Run as <- _;contradiction].
destruct(mem_stores addr(flatten v)(memaddrs s)(memory s))in Run;
injection Run as <- _;[reflexivity|contradiction]. }
subst outcome.
destruct(YbWz s t(strlit "s")hp value Ps Vs Shape
ltac:(pose proof(w2n_lt(Yaa hp(n2w 56)));lia)Run)as(Names & Stable).
assert(G:globals t=globals copied).
{ rewrite Names,Eq;exact(f_equal snd Pure). }
destruct(evaluate_invariants _ _ _ _ Sub)as(Dsub & _ & Bsub & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dput & _ & Bput & _).
exists pre,hp;split;[exact Entry|split;[exact(eq_trans G Gcopy)|split;[|constructor]]].
- intros a High;rewrite(YbAH s t(strlit "s")hp value a Ps Vs Shape ltac:(change(w2n hp+56<=w2n Yy);lia)High Run),Eq.
change(memory finish a=memory pre a);rewrite(f_equal fst Pure:memory finish=memory copied);exact(CopyHigh a High).
- exact Ptr.
- unfold Yo in *;now rewrite G.
- exact Al.
- exact Span.
- now rewrite G.
- now rewrite G.
- rewrite Dput,Eq;change(memaddrs finish=memaddrs pre);rewrite Dsub;exact Dom.
- rewrite Bput,Eq;change(be finish=be pre);rewrite Bsub;exact Byte.
- intros a End;rewrite Stable by exact End.
rewrite Eq;change(memory finish a=memory pre a).
rewrite(f_equal fst Pure:memory finish=memory copied);exact(Older a End).
Qed.

Theorem YkQ4 {F}(en s t:state 64 F)p outcome:
mapped en ->
(forall pre,reached move_body en YbaB pre ->
exists hp,Yo pre hp /\alignment.aligned 3 hp /\w2n hp<=w2n Yy) ->
Yc8Q p=true ->reached move_body en p s ->
evaluate(p,s)=(outcome,t) ->YaU outcome ->
exists pre hp,reached move_body en YbaB pre /\
table_heap_frame pre t hp(Yaa hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow;destruct(YaZq en s t p outcome Map Heap Mark Site Run Flow)as(pre & hp & Entry & _ & _ & Frame).
exists pre,hp;auto.
Qed.
End Qbm1.

Module QdY.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QY QT Qvz QQ QJz QeR Qag Qao QJ Qbv Q4K QaG QN Qbm1 QaO Qad Qeu Qng QaT Qbm0 Qae.

Open Scope N_scope.

Local Abbreviation move_body := (Yh guestFn_move_ether).

Definition Ybu {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first :=
Yak s bs pl rows n bo arr tx log builder msg fence first /\
YbS s bs tx /\YbT s tx /\
forall spec,List.In spec tx_rows ->YfH s tx spec.

Lemma Yeb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte(Tables & Reads & Floor & Links).
split.
- exact(Yz3 s t bs pl rows n bo arr tx log builder msg fence first Data Domain Byte Tables).
- split.
+ exact(YDv s t bs tx Reads(f_equal snd Data)Domain Byte(f_equal fst Data)).
+ split.
* apply(Yhg s t tx Floor);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(YAf s t tx spec Data Domain Byte(Links spec Member)).
Qed.

Theorem YkQ5 {F}(en:state 64 F)p bs pl rows n bo arr tx log builder msg fence first:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->
(forall q args,YJ q(strlit "get_account")args ->
YcC move_body en R q(strlit "get_account")args) ->
Yc8Q p=true ->YdX move_body en R p.
Proof.
intros R Map Ready Read Mark s outcome t Site _ Run Flow.
pose proof(fun pre At=>Ya0V en pre R Map Ready
(fun s t=>Yeb s t bs pl rows n bo arr tx log builder msg fence first)Read At)as Before.
assert(Heap:forall pre,reached move_body en YbaB pre ->
exists hp,Yo pre hp /\aligned 3 hp /\w2n hp<=w2n Yy).
{ intros pre At;destruct(proj1(Before pre At))as(hp & old & fresh & warm & Ptr & Align & Bound & _).
exists hp;auto. }
destruct(YkQ4 en s t p outcome Map Heap Mark Site Run Flow)as(pre & hp & Entry & Frame).
destruct(Before pre Entry)as(Tables & Indexes & Floor & Links).
exact(YrL pre t bs pl rows n bo arr tx log builder msg fence first hp _
Tables Indexes Floor Links Frame).
Qed.
End QdY.

Module QawK.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA QY Qjc QZ QaI Qbn QeR QbW QKX Qbf QaG QQ3 Qaq QdY Qar QaO Qad Qeu Qng QaT QeE Qcd Qae.

Open Scope N_scope.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Yi9f {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(Tables & Indexes & Floor & Links)Ptr Stop Align Span BG TG Domain Byte Keep.
split;[exact(Y0k s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Align Span BG TG Domain Byte Keep)|].
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(Gap:YR bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybp;right;right;right;right;right;auto. }
assert(Segments:forall row,Ybb s hp row ->
Yat(YR bs pl rows n bo arr tx log builder fence first)row ->
forall b len a,YV row b len ->YA b len a ->memory t a=memory s a).
{ intros row(Base & Width & Wide & Contents)Sep b len a Seg[Low End].
destruct(Ycu s hp _ _ _ _ Contents Base Wide b len Seg)
as(FloorB & Size & Limit).
specialize(Sep _ _ b len Gap Seg);unfold YS in Sep.
change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia. }
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Indexes Ptr Stop(proj1 Span)Domain Byte(Cells 8 ltac:(lia))_ _).
+ unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ intros base off q _ _ Ready Apart;exact(Segments q(proj1 Ready)Apart).
- split.
+ apply(Yhg s t tx Floor);intros spec Member;exact(Cells _(field_fit spec Member)).
+ intros spec Member;destruct(Links spec Member)as(h & q & H & Slot & Linked).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first spec(Yv q)
Tables Member Slot)as(h & actual & Hp & _ & Addr & _ & Ready & Apart).
assert(Eq:actual=q)by(exact(Ya6 s h hp actual q Ready(proj1 Linked)Addr));subst actual.
exists stop,q;split;[exact Stop|split;[rewrite Cells by(exact(field_fit spec Member));exact Slot|]].
apply(YpT t hp stop q(proj1 Span)).
exact(Yed s t hp q Linked Domain Byte(Segments q(proj1 Linked)Apart)).
Qed.
End QawK.

Module QKO.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcp QcA Qah Qau Qan Qaj Qdw QaN QawK QfE QQ Qcs Qai Qaf Qao QJ Qcm QKX QaG QN QdY QG Qad QfS Qjx QfN Qae QfW.

Open Scope N_scope.

Theorem YwJ input ctxt initial k en last lower(bs hp nib:word 64)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock last ->
Yo en hp ->aligned 3 hp ->w2n bs<=w2n hp<=w2n Yy ->
w2n YF<=w2n bs ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
exists next,Yo last next /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
memaddrs last=memaddrs en /\be last=be en /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Ptr Al(Room & Hi)Sponge Nib Below Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(Qau.Yad _ _ _ D)as Base.
pose proof(YN _ _(proj1 Map)_ _ At)as Code.
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Lo Fit;apply(YjH en last a ret Code);[|exact Run].
exact(initialized_witness_word input ctxt initial k en last hp nib a lower ret
D At Ptr Hi Fit Nib ltac:(lia)ltac:(lia)Earlier Saved Run Low). }
destruct(Yhk after_block_read en last(w2n hp)ret Code
eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Init:Yf4 en).
{ exists hp;split;[exact Ptr|unfold YsP].
assert(Source:sourceBase<=w2n YF)by(vm_compute;discriminate).
split;[lia|exact(conj Hi Al)]. }
destruct(Yvw QG.entry_call start 0(proj1 Map)Base
(YuT start Map Base)(after_block_read,en)At eq_refl _ _ Run
Logic.I(N.le_0_l _)Init)as(other & PtrAfter & _ & _ & Align).
unfold Yo in H;rewrite H in PtrAfter;injection PtrAfter as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Globals:Y0y en last).
{ intros g Member.
pose proof witness_withdrawal_globals as Checks;rewrite forallb_forall in Checks.
specialize(Checks g Member);apply andb_true_iff in Checks as(Closed & Scope).
exact(Yao _ _ Closed(_,en)Code Scope _ _ Run). }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[|split;[|exact(conj Domain(conj Byte Old))]]]]].
all:apply Globals;unfold Yv2;cbn[List.map List.In];tauto.
Qed.

Theorem YTK input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock last ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
w2n YF<=w2n bs ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
Yak last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Tables Sponge Nib Below Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Hi & BsFit & TxFit & Fence & Msg & First & _).
destruct(YwJ input ctxt initial k en last lower bs hp nib ret
D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)
as(next & Stop & Align & Span & Block & Tx & Domain & Byte & Cells).
exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next
Tables Ptr Stop Align Span Block Tx Domain Byte Cells).
Qed.

Import Qaq.

Theorem Ye2a input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock last ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
w2n YF<=w2n bs ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
Ybu last bs pl rows n bo arr tx log builder msg fence first /\
forall a,YA msg 176 a ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Al & Hi & BsFit & TxFit & Fence & Msg & First & _).
destruct(YwJ input ctxt initial k en last lower bs hp nib ret
D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)
as(next & Stop & Align & Span & Block & Tx & Domain & Byte & Cells).
split.
- exact(Yi9f en last bs pl rows n bo arr tx log builder msg fence first hp next
Live Ptr Stop Align Span Block Tx Domain Byte Cells).
- intros a Cell;unfold YA in Cell;apply Cells;lia.
Qed.

Theorem YkR1 input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock last ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
w2n YF<=w2n bs ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
Ybu last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
exact(proj1(Ye2a input ctxt initial k en last lower
bs pl rows n bo arr tx log builder msg fence first nib ret
D At Earlier Saved Low Live Sponge Nib Below Run)).
Qed.
End QKO.

Module Qawl.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Lemma Yk8q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YXW s tx ->
Yo s hp ->Ybb s hp r ->
Yat owns r ->(forall q,YaM s hp q ->Yaj s tx 8(Yv q) ->Yat(YV q)r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YXW t tx.
Proof.
intros owns(h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
(h0 & q & P0 & Slot & Row & Size)Ptr Ready Outside Peers M T K V Run.
unfold Yo in H,P0;rewrite Ptr in H,P0;injection H as <-;injection P0 as <-.
pose proof(YjU s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(Yoy s t hp ret M Ptr Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L & N & End).
rewrite(W tx 72 _ L N End(proj1(YeZ _ _)Outside tx 72 O));[exact Cell|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(YpT t hp stop q(proj1 Span)).
apply(Yed s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base & WidthQ & Stride & Rep) & _).
destruct(Ycu s hp _ _ _ _ Rep Base Stride b len Seg)as(L & N & End).
exact(W b len a L N End(proj1(YeZ _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YhLY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YXW s tx ->
Yj s bs 72=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YXW t tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Mem:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Mem)as(pre & r & post & Eo & ((_ & Cell) & _));change(Yj s bs 72=Word(Yv r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group r Ir)as(Ready & Away).
apply(Yk8q s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
destruct(Ybg s tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(p & actual & z & Ef & ((_ & Cell) & _)).
assert(In:List.In actual fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s tx 8=Word(Yv actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=pre++r::(post++fresh++warm))by(rewrite Eo;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh++warm))(Yv r)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto.
Qed.
End Qawl.

Module QarH.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Theorem Yaqe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YXW s tx ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YXW t tx.
Proof.
intros G C M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Field:Yj en bs(record_offset row)=Word(Yv item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
apply(Y0B fin t tx Exit).
exact(YhLY en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Y0B s en tx Entry C)Field Me T K V Body).
Qed.
End QarH.

Module QbyZ.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import QbW Qmy Ql2 QPs QxW QeE Qa9.
Import QZy.
Import Qjc.
Lemma YeFB {F}(s t:state 64 F)hp stop(bs:word 64)tx buf:
YfC s tx buf ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->
w2n bs<=w2n buf ->w2n bs<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YfC t tx buf.
Proof.
intros(h & item & H & (D & G) & R & Width & Lo)Ptr New Grow End Bbuf Btx Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact G| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[|exact(conj Width Lo)];apply(YpT t hp stop item Grow).
apply(Yed s t hp item R Dom Byte);intros b len a Seg[L E].
pose proof R as((Base & Wi & Stride & Rep) & _).
destruct(Ycu s hp _ _ _ _ Rep Base Stride b len Seg)as(_ & _ & Roof).
pose proof Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Layout & _);destruct Layout as((F0 & N0 & O0) & K0 & K1 & _).
apply Keep;[destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]|];lia.
Qed.
End QbyZ.

Module QaO4.
Import Qas.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qbb.
Import Qaf3.
Import QNr QN1 QKh.
Import Qg6.
Import QeR Q39 Qaq.
Theorem Yc3X {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YbS s bs tx ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->YbS t bs tx.
Proof.
intros buf Tables Idx Lo End G D B W.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & Rest).
apply(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp hp Tables Idx H);try assumption.
- unfold Yo;now rewrite G.
- lia.
- unfold Yj;apply W;right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply W;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg[L E].
assert(Key:YR bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold YS in Away;apply W;lia.
Qed.
Theorem YaDq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YbS s bs tx ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YbS t bs tx.
Proof.
intros Tables Idx H Ptr Grow D B W.
pose proof Tables as(h & old & fresh & warm & Eq & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & Rest).
unfold Yo in Eq;rewrite H in Eq;injection Eq as <-.
apply(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Ptr Grow D B).
- unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg[L E].
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(FloorB & Size & Roof).
assert(P:YR bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybp;right;right;right;right;right;auto. }
specialize(Away _ _ b len P Seg);unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia.
Qed.
End QaO4.

Module QatV.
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
Import QKX QaG QrT QbyZ.
Import QeR QaO4.
Theorem YcAa input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->YbS en bs tx ->YfC en tx buf ->w2n bs<=w2n buf ->w2n YF<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yak last bs pl rows n bo arr tx log builder msg fence first /\YfC last tx buf /\YbS last bs tx.
Proof.
intros D start Sys Site U P G Idx Cache Bbuf Floor Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(Yac9 input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhk after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:Yf4 en).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:Y0y en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(Yao _ _ OK(_,en)C Check _ _ Run). }
split.
- apply(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold Yv2;cbn[List.map List.In];tauto.
- split;[exact(YeFB en last hp next bs tx buf Cache Hp H(proj1 Span)ltac:(lia)Bbuf ltac:(lia)Dom Byte Old)|exact(YaDq en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H(proj1 Span)Dom Byte Old)].
Qed.
End QatV.

Module Q4c.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz QPs Qcd QaA.
Import QeE QYO Q39.
Import QrT.
Import Qwh.
Import Qbb QlY.
Import QNr Qaf3.
Import QKh Qg6 QN1.
Theorem YcSO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->YV0 s bs key ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t /\YcB t bs.
Proof.
intros R Tables(hp & item & Ptr & Slot & Row & Size & Pos)M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yv item))
by(change(Yj(Yl en)bs 72=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YgZ8 en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaC item hp key(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YhL s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
split;[eapply Ycd;[exact Exit|exact Rt]|].
apply(YmT fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yj in *;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(Yl en)(bs+n2w 72)%w=Word(Yv item));rewrite Entry;exact Slot.
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.

Qed.
Lemma YbG4 {F}initial(s:state 64 F)tx key:Y7S initial s tx key ->YXW s tx.
Proof. intros(h & q & H & S & R & Sz & _);exists h,q;auto 7. Qed.
Lemma Ya4o {F}(s:state 64 F)bs key:YV0 s bs key ->YcB s bs.
Proof. intros(h & q & H & S & R & Sz & _);exists h,q;auto 7. Qed.
End Q4c.

Module Q5d.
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
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Import QNr Q4c.
Theorem Yeyb input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R st ->YXW st tx ->YV0 st bs target ->YfC st tx buf ->w2n bs<=w2n buf ->w2n YF<=w2n bs ->
Ya st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->R last /\YfC last tx buf /\YbS last bs tx.
Proof.
intros D start Sys Site U P R Tables Acc Block Cache Low Floor Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YoL _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[eapply Ycd;[exact Eq|exact Tables]|exact(conj(YiI st last _ _ Eq Cache)(YdD st last _ _ Eq(conj Acc(Ya4o st bs target Block))))].
- pose proof(Ycd st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(YcSO en fin bs pl rows n bo arr tx log builder msg fence first target v Re(YCK st en bs target Entry Block)Me Key Mark)as(Rf & Bf).
pose proof(Yaqe en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y0B st en tx Entry Acc)Me Mark)as Af.
pose proof(Ya2p en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(YiI st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(YaN _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(YcAa input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P(Ycd fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(YdD fin before _ _ Next(conj Af Bf))(YiI fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw & Cw & Iw).
split;[eapply Ycd;[exact Exit|exact Rw]|exact(conj(YiI done_ last _ _ Exit Cw)(YdD done_ last _ _ Exit Iw))].
Qed.
End Q5d.

Module QdmC.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qbb.
Import Qaf3.
Import QNr QN1 QKh.
Import Qg6.
Import QeR.
Theorem Yh5F {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YbS s bs tx ->Yj s tx 40=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbS t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh code_row Tx Mem)as(pre & r & post & Ef & ((_ & Cell) & Size & _)).
change(Yj s tx 40=Word(Yv r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(Yoy s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YjU s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YR bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold Yj.
apply(W base len _ L Le End(proj1(YeZ _ _)Away base len Own));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
apply(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaP s base)rs items ->List.In rw rs ->
Yaj s base(record_offset rw)(Yv q) ->List.In q((old++fresh)++warm) /\Yas q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybg s owner rs items rw Bind Member)as(p & actual & z & Eq & ((_ & Sc) & Wi & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual I)));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q((old++fresh)++warm) /\Yas q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaC _ old bs ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq & Width).
assert(Ne:Yv r<>Yv q)by(intro Eq;pose proof(Ya6 s hp hp r q Ready(proj1 Row)Eq)as ->;change(Yas q=52)in Size;lia).
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End(proj1(YeZ _ _)(proj2 Group r q Ir Iq Ne)b len Seg)C).
Qed.
End QdmC.

Module QdmD.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qbb.
Import Qaf3.
Import QNr QN1 QKh.
Import Qg6.
Import QeR.
Import QdmC.
Lemma Yh5r {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YbS s bs tx ->mapped s ->
Ya s(strlit "k")key ->evaluate(YdR 40 "k",s)=(None,t) ->YbS t bs tx.
Proof.
intros G I M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh code_row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)key(proj1 M)TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Field:Yj en tx 40=Word(Yv item))by(change(Yj(Yl en)tx 40=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
apply(YdD fin t bs tx Exit).
exact(Yh5F en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YdD s en _ _ Entry I)Field Me T K V Body).
Qed.
End QdmD.

Module QbF1.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import Qbf Q39 QfY QacX QaG.
Import QdmD QeR QaO4.
Theorem YgZY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->YbS s bs tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
YbS t bs tx.
Proof.
intros buf R Tables Idx Lo Floor M Buf Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(YDv s t _ _ Idx(f_equal snd Data)D B(f_equal fst Data)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YTM s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yo;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ie:YbS en bs tx)by(apply(YDv s en _ _ Idx Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around);
assert(Rentry:R entry)by(eapply(Ycd en entry);[reflexivity|exact Re]);
pose proof(Yatw entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz;
pose proof(Yc3X entry z bs pl rows n bo arr tx log builder msg fence first Rentry(YdD en entry _ _ eq_refl Ie)Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Iz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycd z u);[unfold u;reflexivity|exact Rz]).
pose proof(Yh5r u mid bs pl rows n bo arr tx log builder msg fence first buf Ru(YdD z u _ _ eq_refl Iz)Mu Key Write)as Iend.
apply(YDv mid t _ _ Iend Gl);[rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))| |exact Mem].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)).
Qed.
End QbF1.

Module Q5n.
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
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 QUA Qwh QrT QfY.
Import QeR QaO4 QbF1.
Theorem Yduz input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let buf:=YE bs in
R ex ->YfC ex tx buf ->Yah bs tx ->Ya ex(strlit "addr")target ->
(forall mark after result rv,Yl mark=Yl ex ->Ya mark(strlit "addr")target ->
evaluate(YdR 8 "addr",mark)=(None,after) ->YfC after tx buf ->
reached(Yh guestFn_ext_code_of)ex(Ymp(Yh guestFn_get_account_optional))after ->
evaluate(Ymp(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
R result /\YfC result tx buf /\YbS result bs tx) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef /\YfC ef tx buf /\YbS ef bs tx.
Proof.
intros D start Sys Site R buf Tables C Order Key Prefix Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yajz _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Rm:R mark)by(eapply Ycd;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
pose proof(Y0A mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YiI ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
destruct(Prefix mark after result rv Entry Addr Mark Ca After Tail)as(Rr & Cr & Ir).
pose proof Rr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & Fence & Msg & First & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YWr start lookup next M(Yad _ _ _ D)Root Hn)as An.
destruct(YmH input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof Tables as(h & o & f & w & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Rk:R lookup)by(eapply(YTM result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(YaWJ result lookup hp next tx buf Cr H Hn(proj1 Span)ltac:(lia)Dom Byte Old)as Ck.
destruct(YdUb lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ck(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code)as(Rf & Cf).
pose proof(YaDq result lookup bs pl rows n bo arr tx log builder msg fence first hp next Rr Ir H Hn(proj1 Span)Dom Byte(fun a _=>Old a))as Ik.
pose proof(YgZY lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ik(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code)as Ifin.
split;[eapply Ycd;[exact Exit|exact Rf]|exact(conj(YiI codefin ef _ _ Exit Cf)(YdD codefin ef _ _ Exit Ifin))].
Qed.
End Q5n.

Module Qbm2.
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
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Theorem Yeyt input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R st ->YbS st bs tx ->YfC st tx buf ->w2n bs<=w2n buf ->w2n YF<=w2n bs ->
Ya st(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->R last /\YfC last tx buf /\YbS last bs tx.
Proof.
intros D start Sys Site U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YoL _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[eapply Ycd;[exact Eq|exact Tables]|exact(conj(YiI st last _ _ Eq Cache)(YdD st last _ _ Eq Idx))].
- pose proof(Ycd st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Y5F en fin bs pl rows n bo arr tx log builder msg fence first target v Re(YmT st en bs Entry(proj2 Idx))High Fit Me Key Mark)as(Rf & Bf).
pose proof(Yaqe en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y0B st en tx Entry(proj1 Idx))Me Mark)as Af.
pose proof(Ya2p en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(YiI st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(YaN _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(YcAa input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P(Ycd fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(YdD fin before _ _ Next(conj Af Bf))(YiI fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw & Cw & Iw).
split;[eapply Ycd;[exact Exit|exact Rw]|exact(conj(YiI done_ last _ _ Exit Cw)(YdD done_ last _ _ Exit Iw))].
Qed.
End Qbm2.

Module Q5t.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 QUA Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QeR Qbm2 Q5n.
Theorem YgaO input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let buf:=YE bs in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YF<=w2n bs ->
R ex ->YcB ex bs ->YXW ex tx ->YfC ex tx buf ->Yah bs tx ->Ya ex(strlit "addr")target ->
w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef /\YfC ef tx buf /\YbS ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
apply(Yduz input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(Yarr mark after bs pl rows n bo arr tx log builder msg fence first target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y0B ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra & Aa).
pose proof(Y4G mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YmT ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply Ycd;[exact Hit|exact Ra]|exact(conj(YiI after result _ _ Hit Ca)(YdD after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycd after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yarr m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y0B after m tx Fm Aa)High Fit M2 K2 Write)as(Rz & Az).
pose proof(Y0A m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YiI after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y4G m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YmT after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Yeyt input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(Yn _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf & Cf & Ifin).
split;[eapply Ycd;[exact Final|exact Rf]|exact(conj(YiI last result _ _ Final Cf)(YdD last result _ _ Final Ifin))].
Qed.
End Q5t.

Module Q5N.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 QUA Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Theorem Yjc8 input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let buf:=YE bs in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YF<=w2n bs ->
R ex ->YV0 ex bs target ->Y7S true ex tx target ->YfC ex tx buf ->Yah bs tx ->Ya ex(strlit "addr")target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef /\YfC ef tx buf /\YbS ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
apply(Yduz input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(Yang true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YJd true ex mark tx target Entry A)Mm Addr Mark)as(Ra & Aa).
pose proof(Yapz mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YCK ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply Ycd;[exact Hit|exact Ra]|exact(conj(YiI after result _ _ Hit Ca)(YdD after result _ _ Hit(conj(YbG4 false after tx target Aa)(Ya4o after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycd after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yang false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YJd false after m tx target Fm Aa)M2 K2 Write)as(Rz & Az).
pose proof(Y0A m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YiI after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact K2).
pose proof(Yapz m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YCK after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Yeyb input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(Yn _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf & Cf & Ifin).
split;[eapply Ycd;[exact Final|exact Rf]|exact(conj(YiI last result _ _ Final Cf)(YdD last result _ _ Final Ifin))].
Qed.
End Q5N.

Module Qhk.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Definition YdG {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
Yak s bs pl rows n bo arr tx log builder msg fence first /\
YfC s tx(YE bs) /\YbS s bs tx.
Definition YdQ {F}(s:state 64 F)bs tx(addr:word 64):=
(w2n Yy<=w2n addr /\w2n addr+20<=dimword 64) \/(Y7S true s tx addr /\YV0 s bs addr).
Lemma Yh2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
YdG s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YdG t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R & C & I)G D B;split;[eapply YPP;eassumption|].
split;[eapply Yxr;[exact C|exact(f_equal snd G)|exact D|exact B|exact(f_equal fst G)]|exact(YDv s t _ _ I(f_equal snd G)D B(f_equal fst G))].
Qed.
Theorem YbsW input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YF<=w2n bs ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->Ya ex(strlit "addr")target ->
YdQ ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
YdG ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Site U P Time Floor(R & C & A & B)Order Key[(High & Fit)|(Ap & Bp)]Run.
- exact(YgaO input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R B A C Order Key High Fit Run).
- exact(Yjc8 input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R Bp Ap C Order Key Run).
Qed.
End Qhk.

Module QbF2.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qaz Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk Qaf3 Qcd.
Import QW9 QaO4 QeE Qbf.
Theorem YcrS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp addr:
YdG s bs pl rows n bo arr tx log builder msg fence first ->YdQ s bs tx addr ->Yo s hp ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YdG t bs pl rows n bo arr tx log builder msg fence first /\YdQ t bs tx addr.
Proof.
intros(R & Cache & Idx)Key Ptr G Dom Byte Keep.
pose proof R as(h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(Pt:Yo t hp)by(unfold Yo;now rewrite G).
split.
- split;[apply(YTM s t bs pl rows n bo arr tx log builder msg fence first hp hp R Ptr Pt Al(conj(N.le_refl _)Lim));try assumption;now rewrite G|].
split;[exact(YaWJ s t hp hp tx _ Cache Ptr Pt(N.le_refl _)ltac:(lia)Dom Byte Keep)|exact(YaDq s t bs pl rows n bo arr tx log builder msg fence first hp hp R Idx Ptr Pt(N.le_refl _)Dom Byte(fun a _=>Keep a))].
- destruct Key as[High|(A & B)];[now left|right].
assert(Carry:forall base off,w2n base+off+8<=w2n hp ->
(exists h item,Yo s h /\Yaj s base off(Yv item) /\YaM s h item /\Yas item=20 /\Y5y h item addr) ->
exists h item,Yo t h /\Yaj t base off(Yv item) /\YaM t h item /\Yas item=20 /\Y5y h item addr).
{ intros base off End(h & item & P & (D & Cell) & Row & Size & Pos);unfold Yo in P;rewrite Ptr in P;injection P as <-.
exists hp,item;split;[exact Pt|split;[split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[apply(Yed s t _ _ Row Dom Byte)|exact(conj Size Pos)].
intros b len a Seg[_ Top];pose proof Row as((Base & Wi & Str & Rep) & _).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & EndB);apply Keep;lia. }
exact(conj(Carry tx 8 ltac:(lia)A)(Carry bs 72 ltac:(lia)B)).
Qed.
End QbF2.

Module Qach.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Ql2.
Theorem YaeJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
forall k,List.In k Ywm ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
intros k InK;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals(Yl s))k);rewrite Exit,<-Entry.
exact(proj1(Yoy en fin hp ret Me Ptr Al Limit Body)k InK).
Qed.
End Qach.

Module Q8H.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(YXW s tx /\w2n Yy<=w2n key /\w2n key+20<=dimword 64) \/Y7S initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:Yl t=Yl s ->
account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A & Hi & Fit)|H];[left;exact(conj(Y0B s t tx E A)(conj Hi Fit))|right;exact(YJd phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(A & Hi & Fit)|H]M Key Run.
- destruct(Yarr s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt & At).
split;[exact Rt|intros _;left;auto].
- destruct(Yang phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt & Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End Q8H.

Module Qa2W.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Qbm2 Q5d Q4c.
Theorem YeMK input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
let buf:=YE bs in YdG ex bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->YdQ ex bs tx target ->Yl mark=Yl ex ->Ya mark(strlit "addr")target ->
evaluate(YdR 8 "addr",mark)=(None,after) ->YfC after tx buf ->
reached(Yh guestFn_ext_code_of)ex(Ymp(Yh guestFn_get_account_optional))after ->
evaluate(Ymp(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
YdG result bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor buf(Tables & C & Tx & Bx)Order Mode Entry Addr Mark Ca After Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct Mode as[(High & Fit)|(A & B)].
{ rename Tx into A,Bx into B.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(Yarr mark after bs pl rows n bo arr tx log builder msg fence first target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y0B ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra & Aa).
pose proof(Y4G mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YmT ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply Ycd;[exact Hit|exact Ra]|exact(conj(YiI after result _ _ Hit Ca)(YdD after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycd after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yarr m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y0B after m tx Fm Aa)High Fit M2 K2 Write)as(Rz & Az).
pose proof(Y0A m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YiI after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y4G m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YmT after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Yeyt input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(Yn _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf & Cf & Ifin).
split;[eapply Ycd;[exact Final|exact Rf]|exact(conj(YiI last result _ _ Final Cf)(YdD last result _ _ Final Ifin))].
}
{
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(Yang true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YJd true ex mark tx target Entry A)Mm Addr Mark)as(Ra & Aa).
pose proof(Yapz mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycd ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YCK ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply Ycd;[exact Hit|exact Ra]|exact(conj(YiI after result _ _ Hit Ca)(YdD after result _ _ Hit(conj(YbG4 false after tx target Aa)(Ya4o after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycd after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yang false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YJd false after m tx target Fm Aa)M2 K2 Write)as(Rz & Az).
pose proof(Y0A m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YiI after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact K2).
pose proof(Yapz m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YCK after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Yeyb input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(Yn _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf & Cf & Ifin).
split;[eapply Ycd;[exact Final|exact Rf]|exact(conj(YiI last result _ _ Final Cf)(YdD last result _ _ Final Ifin))].
}
Qed.
End Qa2W.

Module Qet.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QaV Qjt QjE QdS QY QZ.
Import QAC QGr QgR Qgb.
Import Q8F QoK QdN QdX Qap Qa7.
Import Qag QcZ Qbq QeL QbQ QjP QbA Qi6.
Definition Ymm(i:N):=i=24 \/i=32 \/i=40.
Lemma Yio {F}(s t:state 64 F)ev:
FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") ->
(forall i,Ymm i ->Yj t ev i=Yj s ev i) ->Yab s ev ->Yab t ev.
Proof.
intros Key Cells(fp & Ptr & Low & Len & Fit);exists fp;unfold Y8;unfold Yj in Cells;rewrite Key,!Cells by(unfold Ymm;auto);exact(conj Ptr(conj Low(conj Len Fit))).
Qed.
Lemma Yej {F}(s t:state 64 F)ev:Yx t=Yx s ->Yab s ev ->Yab t ev.
Proof. intro E;apply Yio;[rewrite(f_equal snd E:globals t=globals s)|intros;unfold Yj;rewrite(f_equal fst E:memory t=memory s)];reflexivity. Qed.
Lemma Ybzc {F}(s t:state 64 F)f args p ls rt ev r:
Ydv Y5Y f=true ->mapped s ->YD s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
Yab s ev ->Yab t ev.
Proof.
intros Name M Ev Enter Run P.
destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *;pose proof(YvH _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[24;32;40] ->Yj t ev i=Yj s ev i).
{ intros i In;assert(Away:forall j,List.In j Y3P ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply Ydg in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YAI p en ev _ _ _(proj1 M)Ev(Yyb _ _ Globals) (YvH _ _ Calls)Check Away)as Safe.
exact(YgH p en _(proj1 M)Safe(p,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(Ybw k 5 f((proj1(forallb_forall _ _))Q f(Ymf _ _ Name))vs p ls rt L en t r(proj1 M)Run). }
apply(Yio s t ev);[apply Keys;cbn;auto|intros i I;apply Keep;destruct I as[->|[->| ->]];cbn;auto|exact P].
Qed.
Lemma Ybv4 {F}(s t:state 64 F)ev r:mapped s ->YG ev ->YD s ev ->
evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->Yab s ev ->Yab t ev.
Proof.
intros M Fr Ev Run Flow P;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(Yj s ev 16)as[sp]eqn:Sp.
assert(Read:eval s(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC s ev 16 sp Ev);[apply(Yca s ev 16 M Fr);[lia|reflexivity]|exact Sp]).
destruct(YDF s t ev sp rv Ev Read Run)as(Gl & _ & Rest).
apply(Yio s t ev);[now rewrite Gl| |exact P].
intros i I;unfold Yj;apply Rest;intro Eq;apply Ydg in Eq;unfold Ymm in I;change(dimword 64)with 18446744073709551616 in *;intuition lia.
- exact(Yej s t ev(YNo s t tag ex(proj1 M)Run)P).
Qed.
Lemma Ya7y {F}(s t:state 64 F)ev r:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->Yab s ev ->Yab t ev.
Proof.
intros M Fr Ev Stack Width Run Flow P.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,Ymm i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold Ymm in I;rewrite Yq by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,Ymm i ->YaTn ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;unfold Ymm in I;apply Ydg in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Yio s t ev);[| |exact P].
{ refine(YbD _ _(Ybw _ 6) (Yh guestFn_stack_push)_ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yj;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(YaBr s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End Qet.

Module QaQ0.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import Qbf Q39 QfY QacX QaG.
Theorem Ya8Z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros buf R Tables Lo Floor M Buf Run a High.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YTM s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yo;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around);
assert(Rentry:R entry)by(eapply(Ycd en entry);[reflexivity|exact Re]);
pose proof(Yatw entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycd z u);[unfold u;reflexivity|exact Rz]).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
rewrite Mem,(YalE u mid bs pl rows n bo arr tx log builder msg fence first code_row "k" buf Ru Member Mu Key Write a High).
change(memory z a=memory s a);rewrite(Around a ltac:(right;lia));exact(f_equal(fun pair=>fst pair a)Before).
Qed.
Import Qap Qet.
End QaQ0.

Module QbW1.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import Qet QbQ QdX Qap QmT.
Example ext_keeps_frame_pointer:keeps_key YVV YaB9(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
End QbW1.

Module Qcrc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition normal_or_return(r:option(result 64)) :=
match r with None|Some(panSem.Return _)=>True | _=>False end.

Import Qav.
Theorem YlG9 {F}(s t:state 64 F)sp v:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(Yh guestFn_rlp_validate_items,s)=(Some(panSem.Return v),t) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp).
Proof.
intros C Ptr E.
unfold Yh in E;cbn[guestFn_rlp_validate_items body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite C in L.
destruct(mark_result pc ls rt s z sp mark L Ptr Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(zero & y & [= <-] & Body & ->).
match type of Body with evaluate(Seq ?handler _,?entry)=_=>set(start:=entry)in *;set(h:=handler)in * end.
assert(No:forall(a b:state 64 F)v,evaluate(h,a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(Ydmg _ _ _ _ _ _ a b _ H I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct(Ydl _ _ _ _ _ No Body)as(middle & Hand & Tail).
destruct(Ydmg _ _ _ _ _ _ start middle _ Hand I)as(vs & body0 & ls0 & sh & result0 & parsed & A & L0 & Run & _ & ->).
assert(Cp:code parsed=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
assert(NoR:forall(a b:state 64 F)v,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YbI _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct(Ydl _ _ _ _ _ NoR Tail)as(released & Rel & Finish).
destruct(YbI _ _ _ _ _ Rel I)as(args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert(Va:Ya start(strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
cbn[extra.OPT_MMAP eval set_locals locals]in Args;rewrite Va in Args;injection Args as <-.
cbn[set_locals code]in Look;rewrite Cp in Look.
destruct(Yas6 _ _ _ _ _ _ _ Look Ran)as[G Mem].
pose proof(YoG _ _ _ Finish)as Final. subst y.
change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qcrc.

Module QNg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbP QT Qah QdK QQ Qcrc QN.

Local Opaque evaluate Yi.

Definition scratch_key:=strlit "scratch_ptr".
Definition Yll(sp:word 64)(g:fmap mlstring(panSem.v 64)):=FLOOKUP g scratch_key=Some(ValWord sp).
Lemma YSw sp g k v:YaZF Global k=true ->Yll sp g ->Yll sp(g |+ (k,v)).
Proof. intros Ok V;apply bool_decide_spec in Ok;unfold Yll,scratch_key in *;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || tauto. Qed.
Definition Yk3W:=List.map strlit["acct_empty";"acct_new";"alloc";"get_code";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_fail";"rlp_item_header";"rlp_item_total_unchecked";"rlp_read_length";"scratch_mark";"sk_make";"trap_with";"trie_lookup";"trie_walk";"ws_account_leaf";"ws_get_code"].
Definition Yc8p f:=existsb(fun g=>bool_decide(f=g))Yk3W.
Example scratch_pure_closed:forallb(Qah.entry_ok scratch_key Yc8p)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdVK f:=bool_decide(f=strlit "rlp_validate_items") ||Yc8p f.
Lemma Yg2R {F} sp:@YtB(Yll sp)F YdVK.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold YdVK in Q;apply orb_true_iff in Q as[V|Pure].
- apply bool_decide_spec in V;subst f.
assert(Fn:FLOOKUP Yi(strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(YlG9(set_locals ls s)t sp v(proj1 M)S E).
- destruct(FLOOKUP Yi f)as[[args[b shape]]|]eqn:Decl;unfold lookup_code in L;rewrite Decl in L;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold Yll in *;rewrite(Yao _ _ scratch_pure_closed(_,set_locals ls s)(proj1 M)(YbJG _ _ _ _ _ _ scratch_pure_closed Decl Pure)_ _ E);exact S.
Qed.
Definition Yg2P:=List.map strlit["rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_list_to_slices"].
Definition Ye5s:=Eval vm_compute in fold_left Yp4 Yg2P YdVK.
Lemma Ye5t {F} sp:@YtB(Yll sp)F Ye5s.
Proof. exact(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)Yg2P YdVK(Yg2R sp)). Qed.
End QNg.

Module QaxP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qzm Qagq.
Import Qww QbM4 QsL QavI QtS Qj6 Qpp QaV Qbr QaL Qaw QpH Qbv.
Example mpt_fail_safe:safe_caught_callee 4(strlit "mpt_fail")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Import QNg Qcp5 QdK QbP Qav QaX.
Lemma YfA5 {F}(s t:state 64 F)sp r:
mapped s ->Yll sp(globals s) ->evaluate(YauR,s)=(r,t) ->YaU r ->
r=None /\Yll sp(globals t).
Proof.
intros M Ptr E Flow;pose proof(proj1 M)as C.
unfold YauR,YbVE in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as <- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[|contradiction].
split;[reflexivity|rewrite C in L;exact(Ye5t sp(strlit "rlp_decode_fully")eq_refl vs b ls sh L(dec_clock s)z v M Ptr Body)].
- destruct(bool_decide _)in E.
+ destruct(FLOOKUP _ _)in E;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
exfalso;eapply YcP3;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(Yb9W 15 _
((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
Example decoder_tail_scratch_check:arena_check Ye5s account_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YinQ {F}(s t:state 64 F)sp v:
mapped s ->Yll sp(globals s) ->evaluate(decoder_body,s)=(Some(panSem.Return v),t) ->Yll sp(globals t).
Proof.
intros M Ptr E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & _ & E1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ E1)as(y & z & _ & E2 & ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(en:=st)in * end.
change(evaluate(Seq YauR account_tail,en)=(Some(panSem.Return v),z))in E2.
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;rewrite fix_clock_evaluate in E2.
destruct(evaluate(YauR,en))as[[r|]mid]eqn:Call.
- injection E2 as -> <-;destruct(YfA5 en mid sp _ M Ptr Call Logic.I)as[Bad _];discriminate Bad.
- destruct(YfA5 en mid sp _ M Ptr Call Logic.I)as[_ V].
exact(Yp8 _(YSw sp)_(Ye5t sp)_ decoder_tail_scratch_check mid z _(YP _ _ _ _ Call M)V E2 Logic.I).
Qed.
End QaxP.

Module QTI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbP QT Qww QaxP QdK QQ QNg QN.

Local Opaque evaluate Yi.

Definition Yaq9 f:=bool_decide(f=strlit "decode_account_from_leaf") ||Yc8p f.
Lemma YaVj {F} sp:@YtB(Yll sp)F Yaq9.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold Yaq9 in Q;apply orb_true_iff in Q as[D|Pure].
- apply bool_decide_spec in D;subst f.
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(decoder_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(YinQ(set_locals ls s)t sp v M S E).
- exact(Yg2R sp f(proj2(orb_true_iff _ _)(or_intror Pure))vs pc ls sh L s t v M S E).
Qed.
Definition Ya35:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account"].
Definition YbGu:=Eval vm_compute in fold_left Yp4 Ya35 Yaq9.
Example ext_scratch_check:arena_check YbGu(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcmA {F}(s t:state 64 F)sp v:
mapped s ->Yll sp(globals s) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->Yll sp(globals t).
Proof.
intros M Sp Run.
pose proof(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)Ya35 Yaq9(YaVj sp))as Env.
exact(Yp8 _(YSw sp)_ Env _ ext_scratch_check s t _ M Sp Run Logic.I).
Qed.
End QTI.

Module QbSe.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import Qet QbQ QdX Qap QmT.
Import QbW1 QTI QNg Qcf QbF QaE Qkw.
Definition YfWc f:=Yc8p f ||existsb(fun g=>bool_decide(f=g))(List.map strlit["_rlp_validate_items_body";"decode_account_from_leaf";"ext_code_of";"get_account";"get_account_optional";"get_pre_state_account_optional";"rlp_decode_fully";"rlp_item";"rlp_item_total";"rlp_list_count";"rlp_list_to_slices";"rlp_validate_items";"scratch_alloc";"scratch_release";"ws_get_account_optional"]).
Definition live_keys:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Example ext_live_keys:forallb(fun k=>forallb(Qah.entry_ok k YfWc)(functions guestAst) &&keeps_key k YfWc(Yh guestFn_ext_code_of))live_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfWi {F}(s t:state 64 F)ev rec v:
mapped s ->Ya0 s ev rec ->child_arena s rec ->
(forall i,i<280 ->Yj t ev i=Yj s ev i) ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->Ya0 t ev rec /\child_arena t rec.
Proof.
intros M(Active & Cont & (w & Empty) & base & height & cap & fp & top & B & H & C & Hc & Cf & Bl & Br & Top & Fp & Low & Ord & Bound) (fp' & sp' & Fp' & Sp' & Fit)Fields Run.
assert(G:forall k,List.In k live_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))ext_live_keys k In)as Checks;apply andb_true_iff in Checks as[Closed Check];exact(Yao _ _ Closed(_,s)(proj1 M)Check _ _ Run). }
assert(Pt:FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top))by(exact(YcmA s t top v M Top Run)).
rewrite Top in Sp';injection Sp' as <-.
assert(Ft:FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite G;[exact Fp|unfold live_keys;cbn[List.In List.map];tauto]).
rewrite Fp in Fp';injection Fp' as <-.
split;[|exists fp,top;auto].
unfold Ya0,YD;split;[rewrite G;[exact Active|left;reflexivity]|split;[rewrite G;[exact Cont|right;left;reflexivity]|split]].
- exists w;rewrite G;[exact Empty|right;right;left;reflexivity].
- exists base,height,cap,fp,top;rewrite !Fields by lia;repeat split;tauto.
Qed.
End QbSe.

Module QcgY.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QaA Qa6.
Import QcP.
Import QEH Qaq.
Import QgW QsA QfY QtZ QD8 Qcj Q2z Qap QbA Qbg.
Import QaG Q39 QUA.
Theorem YdT7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret floor child account storage:
let buf:=YE bs in mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YG child ->YeH s floor child account storage ->Ybf s child msg ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,YeH t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data)Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(YPP s en bs pl rows n bo arr tx log builder msg fence first G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(Ym7 s en child msg(f_equal fst Before)Links)as Le.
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
destruct(YaaA entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage(Ycd en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0)(Yh5 en entry _ _ _ _ eq_refl Re)Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Rz & Lz);
pose proof(Yatw entry z bs pl rows n bo arr tx log builder msg fence first(Ycd en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0)Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
pose proof(Ycd z u bs pl rows n bo arr tx log builder msg fence first eq_refl Gz0)as Runtime.
pose proof(Yh5 z u _ _ _ _ eq_refl Rz)as Ru.
destruct(YDx u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru(proj1 Lz)(proj2 Lz))as(h & H & Al & Lim & R).
pose proof(Ybl5 u mid bs pl rows n bo arr tx log builder msg fence first h child account storage(Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz)ltac:(cbn;tauto)Key Write)as Rm.
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End QcgY.

Module Qawm.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qmy QaA.
Theorem YcD0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:Ybb en hp item).
{ pose proof(Yki s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bound b len Own)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(YjU en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(YeZ _ _)Apart b len Own)Cell).
Qed.
End Qawm.

Module QazE.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QaA Qa6.
Import QcP.
Import QEH Qaq.
Import QgW QsA QfY QtZ QD8 Qcj Q2z Qap QbA Qbg.
Import QaG Q39 QUA.
Import Qar Qk2 Qcd Qa4 Qe0 QacX Qawm.
Lemma YVi {F}(s:state 64 F)hp next r:
YaM s hp r ->w2n hp<=w2n next ->YaM s next r.
Proof.
intros((Base & Wi & Str & Rep) & Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Wi|split;[exact Str|]]].
exact(Ylh s s hp next _ _ _(table_lanes r)_ Rep Le Wi eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma YfDg {F}(s:state 64 F)hp next child a b:
YeH s hp child a b ->w2n hp<=w2n next ->YeH s next child a b.
Proof.
intros(A & B & Wa & Wb & Ra & Rb & Sep)Le.
exact(conj A(conj B(conj Wa(conj Wb(conj(YVi s hp next a Ra Le)(conj(YVi s hp next b Rb Le)Sep)))))).
Qed.
Lemma YhkI {F}(s t:state 64 F)child msg(fence first:word 64):
YG child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
(forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->
Ybf s child msg ->Ybf t child msg.
Proof.
intros(Hi & Fit & Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->Y8(memory t)child i=Y8(memory s)child i).
{ intros i Small;unfold Y8;f_equal;apply Above;rewrite Yq by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Small;unfold Y8;f_equal;apply Below;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Ybf in *;rewrite !C,!B by lia;exact Links.
Qed.
Theorem YccT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key child:
Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->
evaluate(YdR(record_offset row)name,s)=(None,t) ->YG child ->Ybf s child msg ->Ybf t child msg.
Proof.
intros R Member M Key Run Fr Links;pose proof R as(h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _).
apply(YhkI s t child msg fence first Fr Fence Msg);[| |exact Links].
- exact(YalE s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run).
- intros a Lo End;exact(YcD0 s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))ltac:(unfold YA;lia)).
Qed.
End QazE.

Module QcDW.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import QgW Qcj QcgY QazE QtZ QbA Qap QVu QsA.
Lemma ordered_region_links {F}(s t:state 64 F)child msg(fence first:word 64):
YG child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
(forall a,w2n child<=w2n a ->memory t a=memory s a) ->
(forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->
Ybf s child msg ->Ybf t child msg.
Proof.
intros(Hi & Fit & Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->Y8(memory t)child i=Y8(memory s)child i).
{ intros i Small;unfold Y8;f_equal;apply Above;rewrite Yq by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Small;unfold Y8;f_equal;apply Below;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Ybf in *;rewrite !C,!B by lia;exact Links.
Qed.
End QcDW.

Module Qaaf.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Import Q8H Qa2W QaQ0 Q1N.
Import Qet QbQ QdX QmT.
Import QbSe QbW1 QTI Qcf Qkw.
Import Qpd Qkl QdN QgW.
Import QcDW QbA Qap.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=
w2n bs<=w2n(Y8(memory s)msg 152) /\w2n bs<=w2n(Y8(memory s)msg 160).
End Qaaf.

Module QdmE.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import QasR Qaka Qfu Q0N Ql2 QxW QaG Qjc Qae Qbf Qa4.
Import Qc9 QaI Qds.
Import QrC Qapa QPs QbmX.
Import Qsz QboY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbQ Qet QmT Q9n Qaw0.
Theorem YiNy {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first value ret:
YG ev ->YG root ->mapped s ->
let tab:=Y8(memory s)ev 168 in
YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yd5 s tab ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0 & fp & top & Ptr & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B))Zero Tab Val Run.
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:Yv a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word tab)by(unfold tab;rewrite Av;apply Ybo).
pose proof(YgZ2 s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)tab value ret Tables(or_introl eq_refl)Field M Tab Zero Val Run)as(New & Regions & High).

exact High.
Qed.
Theorem Ykb2 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
YG ev ->YG root ->mapped s ->
let tab:=Y8(memory s)ev 168 in
YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yd1r s tab ->Yfh2 s tab key ->w2n key+20<=dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B))Space HighKey Fit Tab K V Run.
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:Yv a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yv a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybo).
rewrite <-Addr in Space,Tab.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
assert(Sep:YHk(Yv a)(array_order(table_arrays_at a))(YcT(table_arrays_at a))key(Yas a)).
{ destruct HighKey as[HighKey|Rel].
2:{ rewrite <-Addr in Rel. destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia). now rewrite Wa. }
left;unfold YanC;change(w2n(array_order(table_arrays_at a))+(YcT(table_arrays_at a)+1)*8<=w2n hp)in End;change(w2n hp<=scratchStart)in Limit;lia. }
rewrite <-Wa in Fit;pose proof(YbiI s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YA;lia].
apply(proj1(YeZ(fun base len=>base=addr /\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(Ycu s hp _ _ _ _ Contents Base Wide c width Seg)as(_ & _ & Roof);lia. }

exact High.
Qed.
Theorem YkFJ {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
YG ev ->YG root ->mapped s ->
let tab:=Y8(memory s)ev 168 in
YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Ywu s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B)) (start & Start & Rel)Tab K V Run.
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:Yv a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yv a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybo).
rewrite <-Addr in Tab,Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
destruct(Yccf s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep & Fit).
pose proof(YbiI s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YA;lia].
apply(proj1(YeZ(fun base len=>base=addr /\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(Ycu s hp _ _ _ _ Contents Base Wide c width Seg)as(_ & _ & Roof);lia. }

exact High.
Qed.
End QdmE.

Module QcVT.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbs QaB Qgh QhY QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S QbQ Qet.
Import QdmE Qae.
Theorem Yhng {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:
YG child ->YG root ->mapped s ->
YfD s child rec root bs pl rows n bo arr tx log builder msg fence first ->
YbzR s child ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros Fr Root M Live Empty Run.
set(tab:=Y8(memory s)child 168)in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Yca s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybo s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(At:YfD en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Ynw s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
assert(Post:forall addr,w2n Yy<=w2n addr ->memory fin addr=memory en addr).
{ destruct Empty as[Z|[(Space & addr & Addr & High & Fit)|(addr & Addr & Relative)]].
- exact(YiNy en fin child rec root bs pl rows n bo arr tx log builder msg fence first(Word(n2w 1))rv Fr Root M At Z eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(Ykb2 en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Space High Fit eq_refl eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(YkFJ en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Relative eq_refl eq_refl eq_refl SetCall). }
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
intros addr High;rewrite(f_equal(@memory _ _)FrT:memory t=memory fin);exact(Post addr High).
Qed.
End QcVT.

Module Qby0.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbs QaB Qgh QhY QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S QbQ Qet.
Import QcVT QmT Qae.
Theorem Yd4r {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:
YG child ->YG root ->mapped s ->
YfD s child rec root bs pl rows n bo arr tx log builder msg fence first ->
YbzR s child ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yab s child ->Yab t child.
Proof.
intros Fr Root M Live Key Run;apply(Yio s t child).
- exact(Yaze(Yh guestFn_warm_address)s t _(proj1 M)ltac:(vm_compute;reflexivity)Run).
- intros j I;unfold Yj;apply(Yhng s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Key Run).
destruct Fr as(Low & Roof & _);change(scratchStart<=w2n(child+n2w j)%w);change(w2n child+280<=2965299200)in Roof;unfold Ymm in I;rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Qby0.

Module Qas9.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.
Import Qy8 QWx.
Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import QXl Qby0 Qet QbQ QjF.
Lemma YioM {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YG ev ->YG root ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Ya s(strlit "code_address")key ->Ywu s(Y8(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->Yab s ev ->Yab t ev.
Proof.
intros M Fr Root P Live Word Key E Buf;destruct(YcW s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(Y4K s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
apply(Yej z t ev(f_equal(@Yx _)Frame)).
apply(Yd4r en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M);[exact(Ynw s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)|right;right;exists key;auto|exact Run|exact Buf].
Qed.
Theorem YgGv {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yabg s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->
evaluate(YRL,s)=(None,t) ->Yab s ev ->Yab t ev.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E Buf.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other & ->)|(key & fee & R & Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;exact Buf.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YbXt s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm & At & L).
assert(Bm:Yab mid ev).
{ destruct(YcW s mid None _ _ C)as(p & ls & rt & rv & z & Enter & Call & Frame & _).
apply(Yej z mid ev(f_equal(@Yx _)Frame)).
exact(Ybzc s z(strlit "charge_gas")_ p ls rt ev _ eq_refl M(proj1(proj1(proj2(proj2 Live))))Enter Call Buf). }
refine(YioM mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YP _ _ _ _ C M)Fr Root Pm _ At E Bm).
unfold Ya;now rewrite L.
Qed.
End Qas9.

Module QoH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import Qet QbQ Qcf.
Definition Yik {F}(s:state 64 F)ev rec:=Ya0 s ev rec /\Yab s ev.
Lemma YrU {F}(s t:state 64 F)ev rec:Yx t=Yx s ->Yik s ev rec ->Yik t ev rec.
Proof. intros E(S & B);split;[exact(YhF s t ev rec E S)|exact(Yej s t ev E B)]. Qed.
Theorem Yr8 {F}p(s t:state 64 F)ev rec fuel r:
Yd9(effect_function YcE fuel)p=true ->mapped s ->YG ev ->
Yik s ev rec ->evaluate(p,s)=(r,t) ->YaU r ->Yik t ev rec.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>Yik x ev rec).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(YrU x y ev rec E)).
refine(YtX p s P Transport _(Yoq p s P Transport YcE _ M fuel)M p Static s r t(reached_root _ _)Live Run Flow).
- intros site f args Check Here x body ls rt o z Visit((Ex & Cur & Empty & Sx) & Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key YaOk ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YAd f Check))as K.
exact(Ybw key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YD z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\Ybd z).
{ split;[unfold YD;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w & Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Yge z ev ->Yab z ev ->P z)by(intros St Buf;split;[unfold Ya0;tauto|exact Buf]).
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ apply Finish;[exact(YaK4 x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Ybzc x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Ybv4(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yej x _ ev eq_refl Gx))].
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args body ls rt(proj1 Mx)Enter)as(-> & Width).
apply Finish;[exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Ya7y(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yej x _ ev eq_refl Gx)).
Qed.
End QoH.

Module Qtz.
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
Import Qap QaF.
Local Opaque guestAst Yi evaluate.
Import QEw QeG Q9k ProtectedGlobal Qah QkT Qa6F QU Qab Qae Qad QzA QaA Qak QQ.
Import Parameters.

Import QhH QbQ QbA Qa7V Qa3Y QaK QaUY Qbtx QeG QdW.
Lemma Ykof {F}(s t:state 64 F)child rec ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YjC s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr").
Proof.
intros M Ev Cur Quiet Run.
destruct(Ybe0 _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\FLOOKUP(globals before)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(YadW s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same;injection Same as Mt Gt;rewrite Gt;split;[exact Cur|reflexivity].
- pose proof(YadW s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yg9 handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as St;pose proof(f_equal snd St:globals st=globals s)as G.
assert(Cs:code st=Yi)by exact Hcode.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite G.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite G.
destruct(YJQ st u child rec rv Cs V R Hand)as(_ & Cu & _).
assert(Key:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals st)(strlit "frame_mem_ptr")).
{ refine(YbD _ _(Ybw _ 5)Ymd _ st u _ Cs Hand);vm_compute;reflexivity. }
pose proof(f_equal(@Yx F)Res)as Fin;change(Yx before=Yx u)in Fin;injection Fin as Bm Bg;rewrite Bg;split;[exact Cu|rewrite Key,G;reflexivity]. }
destruct Pre as[R P];destruct(YIT _ _ _ _ R Tail)as(Gl & _);injection End as _ G;now rewrite G,Gl.
Qed.
Lemma YgJ1 {F}(s t:state 64 F)child rec ret:
mapped s ->Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG child ->w2n rec+104<=w2n child ->YjC s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yab s child ->Yab t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(Yag8 s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_ & Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold Yab,Y8 in *;rewrite !Fields by auto.
rewrite(Ykof s t child rec ret M Ev Cur Quiet Run);exact P.
Qed.
End Qtz.

Module QBE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Import lemmas.
Import QoH Qet QhH QbQ Qtz Qel QQl.
Lemma Ycmi {F}(s t:state 64 F)ev rec err rv:
mapped s ->Ybd s ->YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YG ev ->
w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->
Yab s ev ->Yab t ev.
Proof.
intros M Empty Ev Cur Fr Gap Arg Run Buf.
destruct(exception_table_frame s t ev rec err rv M Empty Ev Cur Fr Gap Arg Run)as(_ & Keep).
apply(Yio s t ev);[| |exact Buf].
- refine(YbD _ _(Ybw _ 5)Ymd _ s t _(proj1 M)Run);vm_compute;reflexivity.
- intros i I;unfold Yj;apply Keep;unfold Ymm in I;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros j J E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);cbn in J;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
Lemma YL1 {F}(s t:state 64 F)ev rec:Yl t=Yl s ->Yik s ev rec ->Yik t ev rec.
Proof. intro E;apply YrU;exact(f_equal(@Yx F)E). Qed.
Theorem YaiS {F}(s t:state 64 F)ev rec op:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->Yik s ev rec ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->Yik z ev rec) ->
evaluate(Yz,s)=(None,t) ->Yik t ev rec.
Proof.
intros Fetch M Fr Gap G Transfer Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(YL1 z(set_locals(locals s)z)ev rec eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YL1 z entry ev rec eq_refl Pre)as((Ez & Cz & Bz & Sz) & Gz).
destruct(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et & Ct & Bt & St).
apply(YL1 u t ev rec End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(Ycmi entry u ev rec err v Mz Bz Ez Cz Fr Gap Arg Body Gz).
Qed.
Theorem YhQi {F}(s t:state 64 F)ev rec op fuel:
YvU YcE fuel op=true ->eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->Yik s ev rec ->
evaluate(Yz,s)=(None,t) ->Yik t ev rec.
Proof.
intros Check Fetch M Fr Gap L Call;apply(YaiS s t ev rec op Fetch M Fr Gap L);[|exact Call].
intros z r Run Flow;unfold YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(YkK _ _ _ Path(YaY s op)eq_refl)as(_ & Eq & _);rewrite Eq in Run.
eapply(Yr8 leaf(YaY s op)z ev rec fuel r Check M Fr(YL1 s(YaY s op)ev rec eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End QBE.

Module QHo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import QbE QBE QoH QQl Qak.
Definition YE4 {F}(s:state 64 F):=exists ev rec,YG ev /\w2n rec+104<=w2n ev /\Yik s ev rec.
Definition YcJU {F}(s:state 64 F)(op:word 8):=
YvU YcE 3(w2w op)=true \/(Yc1Z(w2w op)=true /\eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0))).
Lemma YapT {F}(s t:state 64 F):Yl t=Yl s ->YE4 s ->YE4 t.
Proof. intros Eq(ev & rec & Fr & Gap & Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|exact(YL1 s t ev rec Eq Stack)]]. Qed.
Lemma YhZs {F}(s t:state 64 F)(op:word 8):YcJU s op ->
eval s Yan=Some(ValWord(w2w op)) ->mapped s ->YE4 s ->
evaluate(Yz,s)=(None,t) ->YE4 t.
Proof.
intros Check Fetch M(ev & rec & Fr & Gap & Stack)Run;exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Check as[Static|(Pop & Empty)].
- exact(YhQi s t ev rec(w2w op)3 Static Fetch M Fr Gap Stack Run).
- apply(YaiS s t ev rec(w2w op)Fetch M Fr Gap Stack);[|exact Run].
intros z r Body Flow;pose proof(proj2(Yeqx(YaY s(w2w op))z _ r Pop eq_refl(proj1 M)Empty Body))as Eq.
exact(YL1 s z ev rec Eq Stack).
Qed.
End QHo.

Module QbJl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd QcZ Qbq.
Import Qb8N Qeg.
Import QBE QoH Qet.
Lemma YfxP {F}(s t:state 64 F)ev rec a e dst r:
YG ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
Yik s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->
Yik t ev rec.
Proof.
intros Fr Low High A Width((V & C & B & Stack) & G)E.
destruct(YKr a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl & Keep).
split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold Yj in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yq by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Yio s t ev);[now rewrite Gl| |exact G].
intros off I;unfold Yj;apply Keep;right;unfold Ymm in I;rewrite Yq by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yhaa {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->YG ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yik s ev rec ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
Yik t ev rec.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev & _ & _ & St) & _);pose proof St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Ya7(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeC s ev k v Ev);[apply(Yca s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(Ya7(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(Ya7(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ya7(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(Ya0F(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yav;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yav;try discriminate;exact I).
rewrite(YblG s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=YaeD base sp i);set(pb:=YaeD base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(Ya0F(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yav;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yav;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yav;[discriminate|exact Sh]).
rewrite(YblG s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(YaYu _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(YaYu _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcM _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(YcM _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbRg base sp i cap ev Gap Size Li)as(LoA & HiA);destruct(YbRg base sp j cap ev Gap Size Lj)as(LoB & HiB).
pose proof(YfxP s6 u ev rec _ _ pa None Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as <-;exact WidthB) (YL1 s s6 ev rec eq_refl Live)WriteA)as Lu.
destruct(Ybi _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YfxP u z ev rec _ _ pb None Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as <-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-;eapply(YL1 z);[reflexivity|exact Lz]|discriminate End].
Qed.
End QbJl.

Module Q1F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QbyS QBE QoH QbJl QPC QHo.
Lemma YheH {F}(s t:state 64 F)ev rec item sp r:
mapped s ->YG ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->
Yik s ev rec ->evaluate(swap_call,s)=(r,t) ->YaU r ->
Yik t ev rec.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(YL1 u(set_locals(locals s)u)ev rec eq_refl);exact(Yhaa en u ev rec(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(YL1 s en ev rec eq_refl Live)Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YjRb {F}(s t:state 64 F)ev rec item r:
mapped s ->YG ev ->Ya s(strlit "item")item ->
Yik s ev rec ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yaf r ->
Yik t ev rec.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Yr8 _ s x ev rec 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(Yr8 _ s x ev rec 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YP _ _ _ _ Charge M)as Mx.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yhv _ _ _ _ Charge);exact Item).
assert(H:eval x(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC x ev _ _ V);[apply(Yca x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ya7(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(YL1 x(empty_locals x)ev rec eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(YheH x u ev rec item sp _ Mx Fr It Height Test Lx Swap Flow).
* pose proof(YheH x u ev rec item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(Yr8 swap_end u t ev rec 1 r eq_refl(YP _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem YlrK {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->
Yik s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yik t ev rec.
Proof.
intros Range O M Fr Live Run Good;pose proof(Ycck b Range)as L.
unfold QPC.routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(YayQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YayQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(Yccm b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YcC5 b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(YjRb en u ev rec _ result M Fr A Live Body G)as Lu.
exact(YrU u t ev rec End Lu).
Qed.
End Q1F.

Module QdmF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.


Import Qeg QdN Qbf Qtv QaG QgW Qcj.
Import Qet QoH.
Theorem Yi70 {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YG ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Yik s ev rec ->evaluate(YOc,s)=(r,t) ->Yaf r ->Yik t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;pose proof Live as((V & C & B & Stack) & G).
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOC s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)(w2n nbytes) /\evaluate(YPi,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOF x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOE x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Yik u ev rec).
{ split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(Yio s u ev);[now rewrite Gl|intros i I;apply Upper;unfold Ymm in I;intuition lia|exact G]. }
pose proof(Yr8 YPi u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
exact(YrU z t ev rec(eq_trans End Last)Lz).
Qed.
End QdmF.

Module Q1O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import QE6 QdmF QBE QoH.
Lemma Yi7O {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YG ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Yik s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->
Yik t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;rewrite(YaBF s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YOc,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(Yr8(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(Yr8(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yhv s u _ _ E);exact Arg).
assert(Hu:FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite(YbD(strlit "heap_ptr")_(Ybw _ 4) (push_charge nbytes)eq_refl s u None(proj1 M)E);exact Hp. }
exact(Yi70 u t ev rec hp nbytes r(YP _ _ _ _ E M)Fr A Size Hu Hi Lu Run Good).
Qed.
Theorem Yi7U {F} b(s t:state 64 F)ev rec hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Yik s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yik t ev rec.
Proof.
intros Range O M Fr Hp Hi Live Run Good;pose proof(YasF b Range)as L.
unfold routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YaJA b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YaJz b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(Yi7O en u ev rec hp _ result M Fr A Size Hp Hi(YL1 s en ev rec eq_refl Live)Body G)as Lu.
exact(YrU u t ev rec End Lu).
Qed.
End Q1O.

Module QUB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import QbE QBE QoH QQl Qak.
Import QHo Q1F.
Import Q1O Qae.
Definition YcJT {F}(s:state 64 F):=exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy.
End QUB.

Module QdmG.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import QasR Qaka Qfu Q0N Ql2 QxW QaG Qjc Qae Qbf Qa4.
Import Qc9 QaI Qds.
Import QrC Qapa QPs QbmX.
Import Qsz QboY.
Import Qbo Qtv.
Import Qbd QaB QbqW QaIH QnG Qbc Qdl Qbs Qap.
Import QbtI QUB QbQ Qet.
Lemma YhA4 {F}(s t:state 64 F)name src rest ret:
mapped s ->YcJT s ->
evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists u last,mapped u /\(forall addr,w2n Yy<=w2n addr ->memory u addr=memory s addr) /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M(hp & Ptr & Ceiling)Run.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(Yo s p)in H;unfold Yo in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yaa hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(YaB(copy_twenty name src)rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(YP _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yaa hp(n2w 24)));lia)Copy)as(Names & Globals & Kept).
set(stop:=Yaa hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yo u stop)by(unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists u,last;split;[exact(YP _ _ _ _ Copy Mb)|split;[|split;[exact Keys|split;[exact Tail|now rewrite Exit]]]].
intros addr Above;rewrite(Kept addr);[exact(f_equal(fun m=>m addr)Mem)|right].
change(w2n stop<=scratchStart)in Limit;change(scratchStart<=w2n addr)in Above;lia.
Qed.
End QdmG.

Module QdmH.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import QasR Qaka Qfu Q0N Ql2 QxW QaG Qjc Qae Qbf Qa4.
Import Qc9 QaI Qds.
Import QrC Qapa QPs QbmX.
Import Qsz QboY.
Import Qbo Qtv.
Import QaB QbqW QaIH QnG Qbc Qdl Qbs Qap.
Import Qbe QbtI Qbd QCS.
Import QajR QGP Q9n.
Import QUB QbQ Qet.
Import QdmG.
Theorem Yipq {F}(s t:state 64 F)(P:state 64 F->Prop)ret:
(forall x y, (forall a,w2n Yy<=w2n a ->memory y a=memory x a) -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y) ->
mapped s ->evaluate(Yiu,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z /\YcJT z) ->P t.
Proof.
intros Frame M Run Code.
assert(Same:forall x y:state 64 F,Yx y=Yx x ->P x ->P y)by(intros x y Eq;apply Frame;[intros;now rewrite(f_equal fst Eq:memory y=memory x)|intros;now rewrite(f_equal snd Eq:globals y=globals x)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YaUd,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoT _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto)Call)as(Bz & Hz).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(YP _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]Ybc6,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(YbP 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(YP _ _ _ _ Validate Mm).
assert(Bg:P gate)by exact(Same z gate Ec Bz).
assert(Hg:YcJT gate)by(destruct Hz as(h & Hp & Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq YQj Ybc5,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQj,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Same gate after(Ydf _(YbP 12)YQj(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)Bg).
- pose proof(Ydf _(YbP 12)YQj(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
assert(Ha:YcJT after)by(destruct Hg as(h & Hp & Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(YhA4 after fin(strlit "da")YbpK Yai6 ret(YP _ _ _ _ Guard Mg)Ha Decision)as(u & out & Mu & High & Keys & Q & Eq).
assert(Bu:P u)by(exact(Frame after u High Keys(Same gate after Data Bg))).
apply(Same out fin(f_equal(@Yx _)Eq)).
exact(Same u out(Ydf _(YbP 12)Yai6(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)Bu).
Qed.
End QdmH.

Module Qasu.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import QasR Qaka Qfu Q0N Ql2 QxW QaG Qjc Qae Qbf Qa4.
Import Qc9 QaI Qds.
Import QrC Qapa QPs QbmX.
Import Qsz QboY.
Import Qbo Qtv.
Import QaB QbqW QaIH QnG Qbc Qdl Qbs Qap.
Import Qbe QbtI Qbd QCS.
Import QajR QGP Q9n.
Import QUB QbQ Qet.
Import QdmH.
Theorem Yeng {F}(s t:state 64 F)ev ret:
mapped s ->YG ev ->evaluate(Yiu,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->Yab z ev /\YcJT z) ->Yab t ev.
Proof.
intros M Fr Run Code;apply(Yipq s t(fun u=>Yab u ev)ret);[|exact M|exact Run|exact Code].
intros x y High Keys;apply(Yio x y ev).
- apply Keys;discriminate.
- intros i I;unfold Yj;apply High;destruct Fr as(Low & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold Ymm in I;change(scratchStart<=w2n(ev+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Qasu.

Module QKZ.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk Qaf3 Qcd.
Lemma YCQ {F}(s t:state 64 F)bs tx addr:
YdQ s bs tx addr ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YdQ t bs tx addr.
Proof.
intros[High|(A & B)]Eq Dom Byte;[now left|right].
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as G.
assert(Carry:forall base off,(exists hp item,Yo s hp /\Yaj s base off(Yv item) /\YaM s hp item /\Yas item=20 /\Y5y hp item addr) ->
exists hp item,Yo t hp /\Yaj t base off(Yv item) /\YaM t hp item /\Yas item=20 /\Y5y hp item addr).
{ intros base off(h & item & P & (D & Cell) & R & Sz & Pos);exists h,item;split;[unfold Yo;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yj in *;now rewrite Mem]|exact(conj(Yhs s t _ _ Mem Dom Byte R)(conj Sz Pos))]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Definition YasA {F}(s:state 64 F)bs tx ret:=
exists flag addr fee,ret=panSem.RStruct[ValWord(n2w flag);ValWord addr;ValWord(n2w fee)] /\YdQ s bs tx addr.
Lemma YaJt {F}(s t:state 64 F)bs tx ret:
YasA s bs tx ret ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YasA t bs tx ret.
Proof. intros(flag & addr & fee & Val & Key)E D B;exists flag,addr,fee;exact(conj Val(YCQ s t _ _ _ Key E D B)). Qed.
End QKZ.

Module Qb81.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz QPs Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qwh.
Import QKh Qarm Qaf3.
Import QN1 QNr Qg6 Qjc QeE.
Lemma Yf1K {F}(s t:state 64 F)base off hp stop:
(exists h item,Yo s h /\Yaj s base off(Yv item) /\YaM s h item /\Yas item=20) ->
Yo s hp ->Yo t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->w2n base+off+8<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
exists item,Yaj t base off(Yv item) /\YaM t stop item /\Yas item=20 /\Y5y stop item hp.
Proof.
intros(h & item & H & (D & Cell) & R & Width)Ptr Next Al End Room Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
pose proof R as((Base & W & Str & Rep) & _);pose proof Rep as(_ & _ & _ & _ & Roof & _).
exists item;split;[split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|].
split;[apply(YpT t hp stop item ltac:(lia));apply(Yed s t _ _ R Dom Byte)|].
- intros b len a Seg[L E];destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & Cap);apply Keep;lia.
- split;[exact Width|right;split;[exact Roof|split;[exact Al|now rewrite Width]]].
Qed.
Lemma Yejs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YXW s tx ->YcB s bs ->Yo s hp ->Yo t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
Y7S true t tx hp /\YV0 t bs hp.
Proof.
intros(h & old & fresh & warm & H & A & Lim & BsLo & TxLo & Fence & Msg & Hi & _)Acc Block Ptr Next Al End Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(Yf1K s t tx 8 hp stop Acc Ptr Next Al End ltac:(lia)Dom Byte Keep)as(i & S & R & W & P).
destruct(Yf1K s t bs 72 hp stop Block Ptr Next Al End ltac:(lia)Dom Byte Keep)as(j & Sj & Rj & Wj & Pj).
split;[exists stop,i;auto 8|exists stop,j;auto 8].
Qed.
End Qb81.

Module QdmI.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import QasR Qaka Qfu Q0N Ql2 QxW QaG Qjc Qae Qbf Qa4.
Import Qc9 QaI Qds.
Import QrC Qapa QPs QbmX.
Import Qsz QboY.
Import Qbo Qtv.
Import Qbd QaB QbqW QaIH QnG Qbc Qdl Qbs Qap.
Definition copy_twenty name(src:exp 64):prog 64:=
panLang.Call(Some(None,None))(strlit "memcpy")[Var Local name;src;panLang.Const(n2w 20)].
Definition alloc_copy_twenty name src rest:prog 64:=
DecCall name One(strlit "alloc")[panLang.Const(n2w 24)](Seq(copy_twenty name src)rest).
Lemma copy_twenty_frame {F}(s t:state 64 F)name src dst:
mapped s ->Ya s name dst ->w2n dst+20<=dimword 64 ->evaluate(copy_twenty name src,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\YdA s t(w2n dst)20.
Proof.
intros M Key Room Run;destruct(YcW s t None _ _ Run)as(b & ls & rt & ret & z & (vs & Args & Look & _) & Body & Frame & Loc).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args;rewrite Key in Args;destruct(eval s src)as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YVH en z dst 20 ret eq_refl eq_refl ltac:(reflexivity)Room Body)as Cells;pose proof(YMn en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[change(globals(Yl t)=globals s);rewrite Frame;exact Globals|]].
intros q Away;change(memory(Yl t)q=memory s q);rewrite Frame;exact(Cells q Away).
Qed.
Import QcgJ Q9n.
Import QbtI Qb81 Qg6 QKh QNr QN1.
Import Qhk Qaz QW9 Q4c QeR QrT Qbf.
Theorem Yjac {F}(s t:state 64 F)name src rest bs pl rows n bo arr tx log builder msg fence first ret:
YdG s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp u last,Yo s hp /\Ya u name hp /\YdG u bs pl rows n bo arr tx log builder msg fence first /\YdQ u bs tx hp /\
reached(alloc_copy_twenty name src rest)s rest u /\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros(Tables & Cache & Acc & Block)M Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Ceiling & BsFit & TxFit & Fence & Msg & First & Rest).
unfold Yo in Ptr.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(Yo s p)in H;unfold Yo in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yaa hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(YaB(copy_twenty name src)rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(YP _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yaa hp(n2w 24)));lia)Copy)as(Names & Globals & Kept).
set(stop:=Yaa hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yo u stop)by(unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
destruct(Yejs s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Acc Block Ptr S Al ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1)ltac:(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)))as(Au & Bu).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a)by(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)).
assert(Ru:Yak u bs pl rows n bo arr tx log builder msg fence first).
{ apply(YTM s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr S);[apply aligned_align| | | |exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[lia|exact Limit].
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity. }
pose proof(YaWJ s u hp stop tx(YE bs)Cache Ptr S ltac:(lia)ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1)Old)as Cu.
exists hp,u,last;split;[exact Ptr|split;[unfold Ya;rewrite Names;exact K|split;[exact(conj Ru(conj Cu(conj(YbG4 true u tx hp Au)(Ya4o u bs hp Bu))))|split;[right;exact(conj Au Bu)|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]]]]].
Qed.
End QdmI.

Module QaCD.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import QasR Qaka Qfu Q0N Ql2 QxW QaG Qjc Qae Qbf Qa4.
Import Qc9 QaI Qds.
Import QrC Qapa QPs QbmX.
Import Qsz QboY.
Import Qbo Qtv.
Import QaB QbqW QaIH QnG Qbc Qdl Qbs Qap.
Import Qbe QbtI Qbd QCS.
Import QGP QajR Qhk QKZ QdmI.
Theorem YgGz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first orig ret:
let P:=fun u=>YdG u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Ya s(strlit "addr")orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(Yiu,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->
P t /\YasA t bs tx ret.
Proof.
intros P M Original High Fit Run Code.
assert(Transfer:forall x y:state 64 F,Yl y=Yl x ->P x /\YasA x bs tx ret ->P y /\YasA y bs tx ret).
{ intros x y E(Px & Key);split;[eapply Yh2;[exact Px|exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]|exact(YaJt x y _ _ _ Key(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))]. }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YaUd,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoT _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Transfer last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(YP _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]Ybc6,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(YbP 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
assert(Py:P y)by(exact(Yh2 z y _ _ _ _ _ _ _ _ _ _ _ _ Pz Ec D B)).
apply(Transfer fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(YP _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Yh2 y gate _ _ _ _ _ _ _ _ _ _ _ _ Py eq_refl eq_refl eq_refl)).
change(evaluate(Seq YQj Ybc5,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQj,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-.
pose proof(Ydf _(YbP 12)YQj(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg & _ & Bg & _).
split;[exact(Yh2 gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)|].
assert(Kg:Ya gate(strlit "addr")orig)by(unfold gate,mid,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Original).
change(evaluate(If(Cmp Equal(Var Local(strlit "v"))(panLang.Const(n2w 0)))(panLang.Return(Yb6Z 0(strlit "addr")0))panLang.Skip,gate)=(Some(panSem.Return ret),after))in Guard.
destruct(proj2(YdNp _ _ _ _ _ _ _ Guard)ret eq_refl)as(w & W & E).
unfold Ya in Kg;rewrite Kg in W;injection W as <-;exists 0,orig,0;split;[exact E|left;auto].
- pose proof(Ydf _(YbP 12)YQj(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg & _ & Bg & _).
pose proof(Yh2 gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)as Pa.
pose proof(YP _ _ _ _ Guard Mg)as Ma.
rewrite cost_buffer_shape in Decision.
destruct(Yjac after fin(strlit "da")YbpK Yai6 bs pl rows n bo arr tx log builder msg fence first ret Pa Ma Decision)as(hp & u & out & Hp & Key & Pu & Ku & Site & Q & Eq).
apply(Transfer out fin Eq);pose proof(path_mapped _ _ _ _ Ma Site)as Mu.
pose proof(Ydf _(YbP 12)Yai6(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)as EndData.
pose proof(evaluate_invariants _ _ _ _ Q)as(Dq & _ & Bq & _).
split;[exact(Yh2 u out _ _ _ _ _ _ _ _ _ _ _ _ Pu EndData Dq Bq)|].
destruct(YfHA u out hp ret Key Q)as(fee & E);exists 1,hp,fee;exact(conj E(YCQ u out _ _ _ Ku EndData Dq Bq)).
Qed.
End QaCD.

Module QasS.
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
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import QaCD QKZ Qhk QGP.
Theorem YeAS input ctxt s0 k sys s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yiu s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YF<=w2n bs ->
let P:=fun u=>YdG u bs pl rows n bo arr tx log builder msg fence first in
P s ->Yah bs tx ->Ya s(strlit "addr")addr ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->
evaluate(Yiu,s)=(Some(panSem.Return ret),t) ->P t /\YasA t bs tx ret.
Proof.
intros D start Sys Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
apply(YgGz s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in * end.
assert(Reach:reached Yiu s(Yh guestFn_ext_code_of)u).
{ change Yiu with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YaUd).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }
apply(YbsW input ctxt s0 k sys u z lower addr val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Site Reach)U P Time Floor).
- exact(Yh2 s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl).
- exact Order.
- reflexivity.
- left;auto.
- exact Call.
Qed.
End QasS.

Module QcDX.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.
Import Qy8 QWx.
Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
YG ev ->YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals s ->
(forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
Ywu s(Y8(memory s)ev 168)key ->Ywu t(Y8(memory t)ev 168)key.
Proof.
intros Fr(_ & _ & _ & (Av & Sv) & a & b & Tables & (floor & Rows) & A & B)Gl Mem(hp & Hp & Rel).
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & ((HL & NR & _) & _) & _).
assert(Tab:Y8(memory s)ev 168=Yv a)by congruence.
assert(Hd:Y8(memory t)ev 168=Y8(memory s)ev 168).
{ unfold Y8;rewrite Mem;[reflexivity|]. intros i[<-|[<-|[]]]E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Word:forall i,i<=80 ->Y8(memory t)(Yv a)i=Y8(memory s)(Yv a)i).
{ intros i Small;unfold Y8;rewrite Mem;[reflexivity|]. intros j J;apply Ypy;[exact Fr|cbn in J;intuition lia|rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold Yo;now rewrite Gl|]. rewrite Hd,Tab in *;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Import QbF2 Qhk.
Theorem YhYK {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YG ev ->YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>YdG u bs pl rows n bo arr tx log builder msg fence first in
Ready s ->YdQ s bs tx key ->evaluate(delegation_charge,s)=(None,t) ->Ready t /\YdQ t bs tx key.
Proof.
intros M Fr Live Ready Ix Key E;destruct(YcW s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Gl:globals t=globals s)by(change(globals(Yl t)=globals s);rewrite Frame;exact(YbkW en z _ _(or_intror eq_refl)(proj1 M)Run)).
assert(Mem:forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(Yl t)addr=memory s addr);rewrite Frame.
assert(Safe:YeI(Yh guestFn_charge_gas)en addr).
{ apply(YAI(Yh guestFn_charge_gas)en ev(Ydv[]) [64;184]addr(proj1 M) (proj1(proj1(proj2(proj2 Live)))) (Yyb[]0 eq_refl) (YvH[]_ eq_refl)eq_refl Away). }
exact(YgH(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Run). }
pose proof Ix as((hp & old & fresh & warm & H & Al & Lim & Rest) & _).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(YcrS s t bs pl rows n bo arr tx log builder msg fence first hp key Ix Key H Gl D B).
intros addr Bound;apply Mem;intros i In Eq;rewrite Eq in Bound.
destruct Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct In as[<-|[<-|[]]];rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End QcDX.

Module QayL.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import Qaf3.
Import QNr QN1 QKh.
Theorem Yhoc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab addr key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Y7S true s tx addr ->YV0 s bs addr ->Yj s msg 152=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y7S true t tx addr /\YV0 t bs addr.
Proof.
intros Tables Acc Block Slot M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & BsRows & TxRows & Warm & Group & ND & Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_ & Field) & _);change(Yj s msg 152=Word(Yv r))in Field;rewrite Slot in Field;injection Field as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(Yoy s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YjU s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Carry:forall base bytes off q,
YR bs pl rows n bo arr tx log builder fence first base bytes ->
off+8<=bytes ->List.In q(old++fresh) ->Yaj s base off(Yv q) ->
YaM s hp q ->Y5y hp q addr ->
Yaj t base off(Yv q) /\YaM t stop q /\Y5y stop q addr).
{ intros base bytes off q Own Fit Iq(D & Cell)Row Pos;split.
- destruct(Bounds base bytes Own)as(L & N & End);split;[now rewrite Dom|unfold Yj in *].
rewrite(W base bytes _ L N End(proj1(YeZ _ _)Away _ _ Own));[exact Cell|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(YfY2 _ _ _ _(proj1 Span)Pos)].
apply(YpT t hp stop q(proj1 Span));apply(Yed s t _ _ Row Dom Byte).
assert(Ne:Yv r<>Yv q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq.
apply(List.NoDup_remove_2(map Yv(old++fresh))(map Yv siblings)(Yv r)ND).
apply in_or_app;left;rewrite Eq;now apply in_map. }
pose proof(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)as Sep.
intros base' len a Seg C;pose proof Row as((Lo & Wi & Str & Rep) & _).
destruct(Ycu s hp _ _ _ _ Rep Lo Str base' len Seg)as(L & N & End).
exact(W base' len a L N End(proj1(YeZ _ _)Sep _ _ Seg)C). }
assert(Find:forall base rs items row q,
(forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(YaP s base)rs items ->List.In row rs ->
YaM s hp q ->Yaj s base(record_offset row)(Yv q) ->List.In q(old++fresh)).
{ intros base rs items row q Side Bind Member Row QS.
destruct(Ybg s base rs items row Bind Member)as(pre & actual & post & Eq & ((_ & Sc) & _)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
congruence. }
split.
- destruct Acc as(h & q & Ptr & S & R & Size & Pos);unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Find tx tx_rows fresh(Build_record_table 8 20 24 32)q(fun i I=>in_or_app _ _ _(or_intror I))TxRows(or_introl eq_refl)R S)as I.
destruct(Carry tx 72 8 q ltac:(left;right;auto)ltac:(lia)I S R Pos)as(S' & R' & P').
exists stop,q;exact(conj Hp(conj S'(conj R'(conj Size P')))).
- destruct Block as(h & q & Ptr & S & R & Size & Pos);unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
pose proof(Find bs _ old YaC q(fun i I=>in_or_app _ _ _(or_introl I))BsRows Member R S)as I.
destruct(Carry bs 80 72 q ltac:(left;left;left;auto)ltac:(lia)I S R Pos)as(S' & R' & P').
exists stop,q;exact(conj Hp(conj S'(conj R'(conj Size P')))).
Qed.
End QayL.

Module Q0n.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qbb.
Import Qaf3.
Import QNr QN1 QKh.
Import Qg6.
Import QeR.
Theorem YcFn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YbS s bs tx ->Yj s msg 152=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbS t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_ & Cell) & _);change(Yj s msg 152=Word(Yv r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(Yoy s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YjU s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YR bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold Yj.
apply(W base len _ L Le End(proj1(YeZ _ _)Away base len Own));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
apply(YaDr s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(YaP s base)rs items ->List.In rw rs ->
Yaj s base(record_offset rw)(Yv q) ->List.In q(old++fresh) /\Yas q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybg s owner rs items rw Bind Member)as(p & actual & z & Eq & ((_ & Sc) & Wi & _)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q(old++fresh) /\Yas q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaC _ old bs ltac:(intros;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq & Width).
assert(Ne:Yv r<>Yv q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yv(old++fresh))(map Yv siblings)(Yv r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End(proj1(YeZ _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
Qed.
End Q0n.

Module QaoA.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbs QaB Qgh QhY QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S QbQ Qet.
Import QNr QN1 QfY.
Import Qaz Qhk QKZ Q0n QZy QrT QeR QayL.
Theorem Yd4s {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:
YG child ->YG root ->mapped s ->YfD s child rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>YdG u bs pl rows n bo arr tx log builder msg fence first in
Ready s ->YdQ s bs tx addr ->Ya s(strlit "addr")addr ->YbzR s child ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Ready t /\YdQ t bs tx addr.
Proof.
intros Fr Root M Live Ready(R & Cache & Idx)Mode Addr Supported Run.
pose proof(YbSk s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Supported Run)as(_ & _ & _ & _ & a0 & b0 & Rt & _).
set(tab:=Y8(memory s)child 168)in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Yca s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybo s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(At:YfD en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Ynw s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_ & _ & _ & (Av & Sv) & a & b & Tables & Rest).
assert(Field:Yj en msg 152=Word tab)by(change(Yj s msg 152=Word tab);change(Y8(memory s)child 168=Y8(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybo).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
pose proof(Yb9S en fin bs pl rows n bo arr tx log builder msg fence first(YE bs)warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv Tables(Yxr s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl)eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(YcFn en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables(YdD s en _ _ eq_refl Idx)Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
split;[exact(conj Rt(conj(Yxr fin t _ _ Cf(f_equal(@globals 64 F)FrT)(f_equal(@memaddrs 64 F)FrT)(f_equal(@be 64 F)FrT)(f_equal(@memory 64 F)FrT))(YdD fin t _ _ FrT Ifin)))|].
destruct Mode as[High|(Acc & Block)];[now left|right].
destruct(Yhoc en fin bs pl rows n bo arr tx log builder msg fence first tab addr addr(n2w 1)rv Tables(YJd true s en _ _ eq_refl Acc) (YCK s en _ _ eq_refl Block)Field M eq_refl eq_refl eq_refl SetCall)as(Af & Bf).
exact(conj(YJd true fin t _ _ FrT Af)(YCK fin t _ _ FrT Bf)).
Qed.
End QaoA.

Module Q8p.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.
Import Qy8 QWx.
Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import QXl Qby0 Qet QbQ QjF.
Import Qhk QKZ QcDX QaoA.
Lemma YioQ {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YG ev ->YG root ->YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>YdG u bs pl rows n bo arr tx log builder msg fence first in Ready s ->YdQ s bs tx key ->
Ya s(strlit "code_address")key ->Ywu s(Y8(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->Ready t /\YdQ t bs tx key.
Proof.
intros M Fr Root Live Ready Ix Mode Word Key E;destruct(YcW s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(Y4K s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(Yd4s en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M
(Ynw s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yh2 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)(YCQ s en _ _ _ Mode eq_refl eq_refl eq_refl)Addr
ltac:(right;right;exists key;auto)Run)as(Iz & Kz).
split;[eapply Yh2;[exact Iz|exact(f_equal(@Yx _)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)]|exact(YCQ z t _ _ _ Kz(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame))].
Qed.
Theorem Yb6V {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>YdG u bs pl rows n bo arr tx log builder msg fence first in Ready s ->YasA s bs tx ret ->
Yabg s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->
evaluate(YRL,s)=(None,t) ->Ready t /\YasA t bs tx ret /\locals t=locals s.
Proof.
intros M Fr Root Geo Live Ready Ix(flag & addr & num & Shape & Mode)Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other & ->)|(key & fee & R & Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;split;[exact Ix|split;[exists flag,addr,num;auto|reflexivity]].
- pose proof(Project key fee R)as Word;rewrite R in Shape;injection Shape as _ Addr _;subst addr;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YbXt s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm & At & L).
destruct(YhYK s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Live Ix Mode C)as(Im & Km).
assert(Wm:Ya mid(strlit "code_address")key)by(unfold Ya;now rewrite L).
destruct(YioQ mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YP _ _ _ _ C M)Fr Root Pm Im Km Wm At E)as(It & Kt).
split;[exact It|split;[exists 1,key,fee;auto|]].
destruct(YcW mid t None _ _ E)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);exact(eq_trans Names L).
Qed.
End Q8p.

Module QaoL.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.
Import Qy8 QWx.
Import QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import QXl QGP Qar3 QAg.
Definition after_price rest:=Dec(strlit "code_address")One(RField 1(Var Local(strlit "dl")))(Seq YRL rest).
Definition price_and_warm name rest:=DecCall(strlit "dl")(Comb[One;One;One])(strlit "calculate_delegation_cost")[Var Local name](after_price rest).
Import Qas9 Qasu QUB QbQ Qet.
End QaoL.

Module Q71.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QH1.
Definition YapV(rest:prog 64):=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "code_address")]rest.
Definition Yce2 op:=match Yagz op with DecCall _ _ _ _ rest=>rest|_=>panLang.Skip end.
Lemma Ycoo op:op=244 \/op=250 ->Yagz op=YapV(Yce2 op).
Proof. intros[->| ->];reflexivity. Qed.
End Q71.

Module Qatt.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QaJ QaF QbV Qa7 QaE Qet QbQ Qby0.
Definition buffer_setup_leaf(p:prog 64):=(match p with panLang.Store a e=>YuS[64;72;184]a e|_=>false end)||arithmetic_read_only(arithmetic_reader 5)p.
Definition buffer_warm_leaf op(p:prog 64):bool:=buffer_setup_leaf p || match p with
|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=YaCG(Ygx op))
|DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost") &&bool_decide(p=price_and_warm(Ygx op)(Yagz op))
|_=>false end.
Lemma buffer_warm_leaf_cases op p:buffer_warm_leaf op p=true ->buffer_setup_leaf p=true \/p=YaCG(Ygx op) \/p=price_and_warm(Ygx op)(Yagz op).
Proof.
unfold buffer_warm_leaf;rewrite orb_true_iff;intros[L|C];[left;exact L|right];destruct p;try discriminate C;apply andb_true_iff in C as[_ Eq];apply bool_decide_spec in Eq;auto.
Qed.
Example buffer_warm_sites op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)Yb6H(Yn0 op)=true /\
keeps_operand_on_descent(Ygx op)(buffer_warm_leaf op)(Yn0 op)=true /\
fallthrough_check buffer_setup_leaf Yb6H(Yagz op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
Lemma YjOy {F}op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->buffer_setup_leaf q=true ->
YbGz(Yn0 op)s(fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first /\Yab u ev)q.
Proof.
intros M Fr Root Order Q x y R(Px & B)Run.
assert(Ex:YD x ev)by exact(proj1(proj1(proj2(proj2 Px)))).
split.
{ refine(Ygv0 op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Order _ x y R Px Run).
unfold Ye66;apply orb_true_iff in Q as[Store|Read];apply orb_true_iff;[left|now right].
destruct q;try discriminate Store;unfold YuS in *;destruct(frame_offset _)as[w|];try discriminate Store.
apply andb_true_iff in Store as[I S];apply andb_true_iff;split;[|exact S];cbn[existsb]in I |- *;repeat rewrite orb_true_iff in *;tauto. }
apply orb_true_iff in Q as[Store|Read].
+ destruct q;try discriminate Store;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Run with evaluate(panLang.Store ?a ?e,_) = _=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E end.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq _ _ _ x ev dst v Store Ex A V)as(i & scalar & J & -> & ->);
apply(Yio x y ev);[rewrite(proj2(Ybi _ _ _ _ Run));reflexivity|
intros j I;unfold Yj;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro Bad;apply Ydg in Bad;unfold Ymm in I;cbn in J;change(dimword 64)with 18446744073709551616 in *;intuition lia|exact B].
+ exact(Yej x y ev(Ydf _(YbP 5)q Read x y None(YN _ _(proj1 M)_ _ R)Run)B).
Qed.
End Qatt.

Module QauD.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QbQ Qet Qby0.
Lemma Ygwc {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YG root ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Ya s name(ev+n2w 240)%w ->evaluate(YaCG name,s)=(None,t) ->Yab s ev ->Yab t ev.
Proof.
intros M Fr Root P Live Word E Buf;destruct(YcW s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(Y4K s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Pen:P en)by exact(Ynw s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
apply(Yej z t ev(f_equal(@Yx _)Frame)).
exact(Yd4r en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M Pen(YeIJ en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr)Run Buf).
Qed.
End QauD.

Module QcDY.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import Qbz Qjb Qax Qmj Qbi.
Import QrS QaQZ QWx.
Import QNx Qbe.
Definition YgEN(p:prog 64):=(match p with panLang.Store a e=>YuS[184]a e | _=>false end) ||arithmetic_read_only(arithmetic_reader 5)p.
Definition YeSe f:=Ydv(List.map strlit["charge_gas";"extend_memory_cost2";"warm_address";"calculate_delegation_cost";"ext_code_of"])f ||arithmetic_reader 12 f.
Fixpoint Ybex(p:prog 64):bool:=
if excludes_site YN0 YbwM p then true else negb(YN0 p) &&
match p with
|Seq a b=>Ybex a && Ybex b && (excludes_site YN0 YbwM b ||fallthrough_check YgEN YeSe a)
|If _ a b=>Ybex a && Ybex b
|Dec _ _ _ b=>Ybex b
|DecCall _ _ f _ b=>YbwM f && YeSe f &&Ybex b
|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "extend_memory")
|_=>false end.


Section Transfer.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis leaves:forall q,YgEN q=true ->YbGz root start P q.
Hypothesis calls:forall q f args,YeSe f=true ->YJ q f args ->Ybx0 root start P q f args.


End Transfer.
End QcDY.

Module QcVU.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QaB QaF QaJ.
Import Qag Qbe Qak QcZ Qap Qb1 QY Qafe QaQZ.
Local Opaque Yi evaluate.
Lemma Yg7u {F}(s t:state 64 F)k sh es p rv:
mapped s ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->
exists val(mid last:state 64 F),mapped mid /\Yx mid=Yx s /\
locals mid=locals s |+ (k,val) /\evaluate(p,mid)=(Some(panSem.Return rv),last) /\Yx t=Yx last.
Proof.
intros M Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & ->).
assert(L:lookup_code Yi(strlit "extend_memory_cost1")vs=Some(pc,(ls,rt)))by(now rewrite <-(proj1 M)).
set(en:=set_locals ls(dec_clock s))in *.
assert(Check:arithmetic_reader 12(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
pose proof(YbP 12 _ Check vs pc ls rt L en z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists val,mid,u end.
split;[exact(YP _ en z _ Body M)|];split;[exact Data|auto].
Qed.
Lemma Ylhf {F}(s t:state 64 F)g e tail rv:code s=Yi ->
evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return rv),t) ->
Yx t=Yx s \/ evaluate(tail,s)=(Some(panSem.Return rv),t).
Proof.
intros C Run;destruct(Y3u _ _ _(panLang.Return e)_ _ eq_refl Run)as(w & _ & E).
destruct(bool_decide(w=n2w 0));[now right|left].
eapply(Ydf _(YbP 0) (panLang.Return e)eq_refl s t _);[exact C|exact E].
Qed.
End QcVU.

Module QdmJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QaB QaF QaJ.
Import Qag Qbe Qak QcZ Qap Qb1 QY Qafe QaQZ.
Local Opaque Yi evaluate.
Import QcVU QaE Qbq Qhz QZ QacB Qet QbQ Qbw Qac.
Theorem YkoN {F}(s t:state 64 F)ev rv:
mapped s ->YG ev ->YD s ev ->
evaluate(Y5t,s)=(Some(panSem.Return rv),t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Ev Run;destruct(Yg7u _ _ _ _ _ _ _ M Run)as(a & m & u & Mm & Dm & Lm & Tail & End).
unfold Yj;rewrite(f_equal fst End:memory t=memory u).
destruct(Ylhf _ _ _ _ _ _(proj1 Mm)Tail)as[Du|Cont].
{ rewrite(f_equal fst Du:memory u=memory m),(f_equal fst Dm:memory m=memory s);reflexivity. }
destruct(returned_decl _ _ _ _ _ _ _ Cont)as(saved & q & Read & B & ->).
destruct(Yj m ev 32)as[len]eqn:Len.
assert(Em:YD m ev)by(unfold YD;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
change(eval m(Yf3 32)=Some saved)in Read.
rewrite(YeC m ev 32 len Em(Yca m ev 32 Mm Fr ltac:(lia)eq_refl)Len)in Read;injection Read as <-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaB store _ _ _ _ eq_refl B)as(v & First & After)end.
pose proof(YP _ entry v _ First Mm)as Mv.
destruct(Yg7u _ _ _ _ _ _ _ Mv After)as(b & m2 & u2 & Mm2 & D2 & L2 & Rest & End2).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(YaB store _ _ _ _ eq_refl Rest)as(fin & Second & Last)end.
destruct(Ybi _ _ _ _ First)as(Lv & Gv).
assert(Em2:YD m2 ev)by(unfold YD;rewrite(f_equal snd D2:globals m2=globals v),Gv;exact Em).
assert(Saved:Ya m2(strlit "saved")len)by(unfold Ya;rewrite L2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbE m2 fin _(Var Local(strlit "saved"))_ len(Ydy m2 _ ev 32 Em2)Saved Second)as(_ & Restored & _).
pose proof(YP _ m2 fin _ Second Mm2)as Mf.
assert(Done:Yx u2=Yx fin)by(eapply(Ydf _(YbP 0)_ _ fin u2 _(proj1 Mf)Last);reflexivity).
change(memory q(ev+n2w 32)%w=memory s(ev+n2w 32)%w).
rewrite(f_equal fst End2:memory q=memory u2),(f_equal fst Done:memory u2=memory fin),Restored.
unfold Yj in Len;rewrite <-(f_equal fst Dm:memory m=memory s);symmetry;exact Len.
Unshelve. all:reflexivity.
Qed.
End QdmJ.

Module QbF3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q0v QaX.
Import QaF0.
Import backend_common.
Import QaSp QdQ Qat Qbd.
Import Qql Qmj.
Import Qp4 QaB QaF QaJ.
Import Qag Qbe Qak QcZ Qap Qb1 QY Qafe QaQZ.
Local Opaque Yi evaluate.
Import QcVU QaE Qbq Qhz QZ QacB Qet QbQ Qbw Qac.
Import QdmJ Qaf QJ.
Theorem YciT {F}(s t:state 64 F)ev rv:
mapped s ->YG ev ->YD s ev ->evaluate(Y5t,s)=(Some(panSem.Return rv),t) ->
Yx t=Yx s.
Proof.
intros M Fr Ev E;unfold Yx;f_equal;[|exact(YbkW s t _ _(or_introl eq_refl) (proj1 M)E)].
apply functional_extensionality;intro a;destruct(decide(a=(ev+n2w 32)%w))as[->|Away];[exact(YkoN s t ev rv M Fr Ev E)|].
exact(YgH Y5t s a(proj1 M) (YcPT s ev a(proj1 M)Ev Away) (Y5t,s) (reached_root _ _)eq_refl _ t E).
Qed.
End QbF3.

Module QcVV.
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
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Import Qaw Qae.
Import Parameters.
Lemma YkN3 {F}(s t:state 64 F)fp sp amount rv:
code s=Yi ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->
Ya s(strlit "n")amount ->
evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return rv),t) ->
w2n fp+w2n amount<=w2n sp.
Proof.
intros C Fp Sp Order Bytes Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv & u & Read & First & _).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in Read;rewrite Fp in Read;injection Read as <-.
apply Y0H in First;[|exact C];destruct First as(Test & _).
destruct(YMW _ _ _ Test)as(avail & n & Diff & Narg & Enough).
destruct(YaR8 _ _ _ _ Diff)as(lim & p & High & Plocal & ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as <-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as <-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg;rewrite Bytes in Narg;injection Narg as <-.
rewrite word_sub_w2n in Enough by(apply WORD_LS;exact Order);lia.
Qed.
End QcVV.

Module Qbo5.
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
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Import Qaw Qae.
Import Parameters.
Import QcVV QVC Q35 Qpd Qag.
Lemma YkN2 {F}(s t:state 64 F)fp rv:
code s=Yi ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return rv),t) ->
memory t=memory s /\exists q,globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Fp Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(p & u & P & First & ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some p)in P;rewrite Fp in P;injection P as <-.
apply Y0H in First;[|exact C];destruct First as(Test & Next).
destruct(YMW _ _ _ Test)as(avail & n & _ & Narg & _).
cbn[eval set_var set_locals locals]in Narg;rewrite FLOOKUP_UPDATE in Narg.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(q & v & Q & Second & ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Q;rewrite !FLOOKUP_UPDATE in Q;cbn in Q;rewrite Narg in Q.
assert(E:q=ValWord(Yaa fp n))by(unfold Yaa;rewrite align_bitwise_and;injection Q as <-;reflexivity).
subst q;apply Y0H in Second;[|exact C];destruct Second as(_ & Done).
apply(YcfN _ _ _ fp(Yaa fp n)_)in Done;
try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_ & Mem & G);split;[exact Mem|exists(Yaa fp n);exact G].
Qed.

Definition YbxL e:prog 64:=panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[e].
Theorem Ycy1 {F}(s t:state 64 F)e fp sp amount:
code s=Yi ->Y7 s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->
eval s e=Some(ValWord amount) ->evaluate(YbxL e,s)=(None,t) ->
w2n fp+w2n amount<=w2n sp /\Y7 t /\locals t=locals s /\memory t=memory s /\
exists q,globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Arenas Fp Sp Order Arg E.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in E;cbn[YbxL evaluate_body extra.OPT_MMAP]in E;rewrite Arg in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_frame_mem_alloc,entry))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as <-].
split;[exact(YkN3 entry u fp sp amount _ C Fp Sp Order eq_refl Run)|].
split;[exact(YcQX entry u _ C Arenas Run)|split;[reflexivity|exact(YkN2 entry u fp _ C Fp Run)]].
Qed.
End Qbo5.

Module Qcrd.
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
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Import Qaw Qae.
Import Parameters.
Import QcVV QVC Q35 Qpd Qag.
Import Qae3 Qbo5.
Theorem YgTH {F}(s t:state 64 F)e fp sp amount:
code s=Yi ->w2n sp<=scratchEnd ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->
eval s e=Some(ValWord amount) ->evaluate(YbxL e,s)=(None,t) ->
globals t=globals s |+ (strlit "frame_mem_ptr",ValWord(Yaa fp amount)) /\w2n fp+w2n amount<=w2n(Yaa fp amount)<=w2n sp.
Proof.
intros C Roof Fp Sp Order Arg E.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in E;cbn[YbxL evaluate_body extra.OPT_MMAP]in E;rewrite Arg in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_frame_mem_alloc,entry))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as <-].
destruct(Yeuv entry u fp sp amount _ C Fp Sp Order Roof eq_refl Run)as(_ & _ & G & Fit);exact(conj G Fit).
Qed.
End Qcrd.

Module QbtK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Import Qbo5 Q29 QaY Qne QgR QZ QapV QLI.
Definition capacity_delta:=Op Sub[Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add[Yf3 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(Yfl(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(YbxL capacity_delta)(Seq(YEx slack_start capacity_delta)install_capacity).


Lemma eval_capacity_delta {F}(s:state 64 F)cap nc:Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.

Lemma YgTG {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap nc:word 64):
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t /\locals t=locals s /\Yj t ev 24=Word base /\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
destruct(Ya3 _ _ _ _ Run)as(u & Alloc & Rest);destruct(Ya3 _ _ _ _ Rest)as(v & Clear & Store).
destruct(Ycy1 s u _ fp sp(nc-cap)%w(proj1 M)(proj1 Live)Fp Sp Ord
(eval_capacity_delta s cap nc Cap New)Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2 Live))))).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YP _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Yf3 24)=Some(ValWord base)).
{ apply(YeC u ev);[exact Ev|apply(Yca u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(Yf3 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YNX u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count
ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv & Gv & W).
pose proof(proj1(Ybi _ _ _ _ Store))as Lt;pose proof(proj2(Ybi _ _ _ _ Store))as Gt.
assert(Addr:eval v(Yfl(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply Ydy;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
pose proof(proj2(proj2(YbE _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:Y7 t).
{ destruct Au as(h & f & top & Ptr & Good);exists h,f,top;split;[unfold YaL;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[|split;[congruence|split;[|lia]]].
- pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(YfVP s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order At);try assumption.
+ intros k I;rewrite Gt,Gv;apply Keys;exact I.
+ split;[intros a H;rewrite Wt by(apply Ypy;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu|intros a H _ Dif;exact(High a H Dif)].
- unfold Yj;rewrite High;[exact Base|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa7.Ydg ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
End QbtK.

Module Qb2h.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Import Qbo5 Q29 QaY Qne QgR QZ QapV QLI.
Definition capacity_delta:=Op Sub[Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add[Yf3 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(Yfl(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(YbxL capacity_delta)(Seq(YEx slack_start capacity_delta)install_capacity).


Lemma eval_capacity_delta {F}(s:state 64 F)cap nc:Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.

Import Qcrd QbtK Qae.
Definition Yb82 {F}(s:state 64 F)ev(base required:word 64):=
exists cap fp,Yj s ev 24=Word base /\Yj s ev 40=Word cap /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n base /\w2n required<=w2n cap /\w2n base+w2n cap<=w2n fp.
Lemma YkJG {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap nc:word 64):
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yb82 t ev base nc.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
pose proof(YgTG s t ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run Live)as(_ & _ & Bt & _).
destruct(Ya3 _ _ _ _ Run)as(u & Alloc & Rest);destruct(Ya3 _ _ _ _ Rest)as(v & Clear & Store).
destruct(Ycy1 s u _ fp sp(nc-cap)%w(proj1 M)(proj1 Live)Fp Sp Ord
(eval_capacity_delta s cap nc Cap New)Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2 Live))))).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YP _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Yf3 24)=Some(ValWord base)).
{ apply(YeC u ev);[exact Ev|apply(Yca u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(Yf3 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YNX u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count
ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv & Gv & W).
pose proof(proj1(Ybi _ _ _ _ Store))as Lt;pose proof(proj2(Ybi _ _ _ _ Store))as Gt.
assert(Addr:eval v(Yfl(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply Ydy;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
assert(SP:w2n sp<=scratchEnd)by(change scratchEnd with 2965299200;lia).
destruct(YgTH s u _ fp sp(nc-cap)%w(proj1 M)SP Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Gp & FitQ).
exists nc,(Yaa fp(nc-cap)%w);split;[exact Bt|split;[exact(proj1(proj2(YbE _ _ _ _ _ _ Addr Nv Store)))|]].
split;[rewrite Gt,Gv,Gp,FLOOKUP_UPDATE;reflexivity|];rewrite word_sub_w2n in FitQ by(apply WORD_LS;exact Grow);repeat split;lia.
Qed.
End Qb2h.

Module QcgZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import QY QZ QbA QU Qbe QaE Qa5j Qb2h QbQ Qet Qa7.
Lemma Yduv {F}(s t:state 64 F)dst len addr size base newlen rv ev:
mapped s ->YG ev ->YD s ev ->
eval s dst=Some(ValWord addr) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n addr ->w2n addr+size<=w2n ev ->Ya s(strlit "nlen")newlen ->
Yb82 s ev base newlen ->evaluate(Ybey dst len,s)=(Some(panSem.Return rv),t) ->Yab t ev.
Proof.
intros M Fr Ev D N Low High New(cap & fp & Base & Cap & Fp & Floor & Fit & EndCap)Run.
destruct(YaB(YEx dst len)_ _ _ _ eq_refl Run)as(u & Clear & Rest).
destruct(YaB(panLang.Store(Yfl(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v & Store & End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YNX s u dst len addr size(proj1 M)D N ltac:(change(size+32<18446744073709551616);lia)ltac:(pose proof(w2n_lt ev);lia)Clear)as(Loc & Gl & W).
assert(A:eval u(Yfl(strlit "ev")32)=Some(ValWord(ev+n2w 32)%w))by(apply Ydy;now rewrite Gl).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(Ya u(strlit "nlen")newlen);unfold Ya in *;now rewrite Loc).
destruct(YbE _ _ _ _ _ _ A V Store)as(_ & Length & Other).
assert(Gv:globals v=globals s)by exact(eq_trans(proj2(Ybi _ _ _ _ Store))Gl).
assert(Data:Yx t=Yx v)by(exact(Ydf _(YbP 0) (panLang.Return(panLang.Const(n2w 0)))eq_refl v t _(proj1(YP _ _ _ _ Store(YP _ _ _ _ Clear M)))End)).
apply(Yej v t ev Data);unfold Yab,Y8;exists fp;rewrite Gv.
assert(Keep:forall i,i=24 \/i=40 ->memory v(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i I;rewrite Other;[apply W;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia|intro E;apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;intuition lia]. }
unfold Yj in Base,Cap;rewrite(Keep 24(or_introl eq_refl)),(Keep 40(or_intror eq_refl)),Length,Base,Cap;cbn[theWord];auto.
Qed.
End QcgZ.

Module Qbwa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Import Qbo5 Q29 QaY Qne QgR QZ QapV QLI.
Import QbtK QaC.
Definition cap_name:=strlit "ncap".
Definition growth_choice:=match growth_arm with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition initial_capacity:=match growth_arm with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition proposed_capacity(c len:word 64):=if w2n c <? w2n len then(len+n2w 1024)%w else c.
Definition choice_state {F}(s:state 64 F)(c len:word 64):=
if w2n c <? w2n len then set_var cap_name(ValWord(len+n2w 1024)%w)s else s.
Lemma doubled_capacity {F}(s:state 64 F)cap:Ya s(strlit "cap")cap ->
eval s initial_capacity=Some(ValWord(cap*n2w 2)%w).
Proof. intro C;cbn[initial_capacity growth_arm YcX Yh guestFn_extend_memory body eval extra.OPT_MMAP];rewrite C;reflexivity. Qed.
Lemma capacity_choice_run {F}(s t:state 64 F)c len:
Ya s cap_name c ->Ya s(strlit "nlen")len ->evaluate(growth_choice,s)=(None,t) ->
t=choice_state s c len.
Proof.
intros C L E.
change(evaluate(If(Cmp Lower(Var Local cap_name)(Var Local(strlit "nlen")))
(Assign Local cap_name(Op Add[Var Local(strlit "nlen");panLang.Const(n2w 1024)]))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite C,L in E.
cbn[ValWord]in E;change(word_cmp Lower c len)with(c <+ len)%w in E;rewrite word_lo_w2n in E;unfold choice_state.
destruct(w2n c <? w2n len);cbn[ValWord]in E.
- change(bool_decide(n2w 1=n2w 0:>word 64))with false in E;cbn iota in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite L in E;cbn in E;destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(n2w 1024+n2w 0:word 64)%w with(n2w 1024:word 64)in E;injection E as <-;reflexivity.
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as <-;reflexivity.
Qed.
Lemma proposed_room c len:w2n len+1024<dimword 64 ->w2n len<=w2n(proposed_capacity c len).
Proof.
intros Fit;unfold proposed_capacity;destruct(w2n c <? w2n len)eqn:Small;[|apply N.ltb_ge in Small;exact Small].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1024:word 64))with 1024;rewrite N.mod_small by lia;lia.
Qed.

Theorem YiX3 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap newlen:word 64):
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t /\Yj t ev 24=Word base /\w2n base+w2n newlen<=w2n ev /\
(forall k w,k<>cap_name ->Ya s k w ->Ya t k w).
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya3 _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yav;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply Yav;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
pose proof(Ynw s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(YgTG after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc
Ma Fr Root Order ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest Pa)as(Pu & Lu & Bu & Room).
split;[unfold P;apply(Ynw u);[reflexivity|reflexivity|reflexivity|exact Pu]|].
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply YcI;[congruence|unfold Ya;rewrite Lu;apply Keep;assumption].
Qed.
End Qbwa.

Module Qcg0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Import Qbo5 Q29 QaY Qne QgR QZ QapV QLI.
Import QbtK QaC.
Import Qbwa Qb2h.
Theorem YiX2 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap newlen:word 64):
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yb82 t ev base newlen.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya3 _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yav;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply Yav;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
pose proof(Ynw s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(YkJG after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc
Ma Fr Root Order ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest Pa)as(c & f & Bc & Cc & PtrFinal & Low & Le & Fits).
exists c,f;repeat split;try assumption;lia.
Qed.
End Qcg0.

Module Qcre.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add[Yf3 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match YcX with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq(If expansion_cond growth_arm panLang.Skip)(Ybey clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(Yf3 32)(Dec(strlit "cap")One(Yf3 40)
(Dec(strlit "nlen")One(Op Add[Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:YcX=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.

Import QbA QY Q29 QcgZ Qcg0 Qb2h QbQ.
Theorem YiFV {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N)rv:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(YcX,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yab s ev ->Yab t ev.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Floor Enough Limit Run P Live Buf.
pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YahL in Run by(rewrite YTj by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(YeC s ev 32 _ Ev(Yca s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(Yf3 40)=Some v2)in R2.
rewrite(YeC s ev 40 _ Ev(Yca s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yav;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yav;[discriminate|apply Yav;[discriminate|exact Size]]).
change(eval cstate(Y2D "len" "expand_by")=Some v3)in R3.
rewrite(Y0D _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yav;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yav;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YahL in B3 by(rewrite YTj by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeC entry ev 24 _ Ev(Yca s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Yf3 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Pe:P entry)by exact(Ynw s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
assert(R:Yb82 entry ev(n2w base) (n2w(len+size))).
{ destruct Buf as(f & Fp & _ & _ & EndCap);exists(n2w cap),f;split;[exact Base|split;[exact Cap|split;[exact Fp|]]].
unfold Y8 in EndCap;unfold Yj in Base,Cap;rewrite Base,Cap in EndCap;cbn[theWord]in EndCap;rewrite !w2n_n2w,!N.mod_small in EndCap |- * by lia;repeat split;try assumption;repeat rewrite w2n_n2w,N.mod_small by lia;lia. }
change(Yab u3 ev);exact(Yduv entry u3 clear_address expand_quantity(n2w(base+len))size(n2w base)(n2w(len+size))rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New R B3).
Qed.
End Qcre.

Module Qcrf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q35 Qne Qpd QQ QaJ Q8T QaF Qak Qap Qaw Qay Qag QG Qbv QaB QbV QCe.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qa5j QU QT QaX Qbd QY Qbq QcZ Qhz QcK Qkk QaNg QhS Qcf QN.
Local Opaque evaluate.
Import Q29 Qbwa QaE.
Import QcgZ Qcg0 Qb2h QbQ.
Theorem YiYd {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N)(fp sp:word 64)rv:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(YcX,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yab s ev ->Yab t ev.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run P Live Buf.
pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YahL in Run by(rewrite YTj by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(YeC s ev 32 _ Ev(Yca s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(Yf3 40)=Some v2)in R2.
rewrite(YeC s ev 40 _ Ev(Yca s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yav;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yav;[discriminate|apply Yav;[discriminate|exact Size]]).
change(eval cstate(Y2D "len" "expand_by")=Some v3)in R3.
rewrite(Y0D _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yav;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yav;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaB(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
assert(Pe:P entry)by exact(Ynw s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
destruct(YiX3 entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Root Order Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch Pe)as(Pm & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YP _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeC mid ev 24 _(proj1(proj1(proj2(proj2 Pm)))) (Yca mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Yf3 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(YiX2 entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Root Order Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch Pe)as Reservation.
change(Yab u3 ev).
exact(Yduv mid u3 clear_address expand_quantity(n2w(base+len))size(n2w base) (n2w(len+size))rv ev Mm Fr(proj1(proj1(proj2(proj2 Pm))))A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Reservation Tail).
Qed.
End Qcrf.

Module QcDZ.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QbQ.
Import Qcre Qcrf.
Lemma Yj95 {F} op(u v out:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first val:
(op=244 \/op=250) ->mapped u ->YG ev ->w2n rec+104<=w2n ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
reached(Yn0 op)u YcX v ->YfD v ev rec root bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(locals v)(strlit "expand_by")<>Some(ValWord(n2w 0:word 64)) ->evaluate(YcX,v)=(Some(panSem.Return val),out) ->
Yab v ev ->Yab out ev.
Proof.
intros Op Mu Ev Gap Fr Order R Pv Nonzero Expand Buf;pose proof Buf as(fp & Fp & Floor & Len & Cap).
pose proof(path_mapped _ _ _ _ Mu R)as Mv;destruct(Yf5x op u v Op(proj1 Mu)R)as(amount & Sz & Bound).
destruct(proj1(proj2 Pv))as(f & sp & Fp' & Sp & Ord & Below);rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(Y8(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=Y8(memory v)ev 24)in *;set(len:=Y8(memory v)ev 32)in *;set(cap:=Y8(memory v)ev 40)in *.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybo).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybo).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybo).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(intro E;apply Nonzero;rewrite <-E;exact Sz').
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
- exact(YiFV v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Fr Order B L C Sz' NZ Floor Within ltac:(lia)Expand Pv Buf).
- exact(YiYd v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Fr Order B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Pv Buf).
Qed.
End QcDZ.

Module Qaul.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import Qbz Qjb Qax Qmj Qbi.
Import QrS QaQZ QWx.
Import QNx Qbe.
Import QaE QQ QacB Qet QbQ QjF Qa7 QaJ QaF Qce.
Import Qar3 QGP Qasu Qby0 Q7S QUB.
Import QcDY QbF3 Qahc.
Import QcDZ Qagg.
Import Q71 Qatt.
Definition remaining_setup_call f:=Yb6H f &&negb(bool_decide(f=strlit "ext_code_of")).
Example remaining_setup_checks op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)remaining_setup_call(Yn0 op)=true /\
fallthrough_check buffer_setup_leaf remaining_setup_call(Yce2 op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
End Qaul.

Module QCX.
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
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import QEH QM5 QaA QaW QfV Qai Qfh QZ QgL Qgu QN QT.
Import QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax Qba Qbk Qfz.
Import QG QbB QbG Qfj Qav QQ Qam Qa0 Qag Qak Qaa QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao.
Import QbO Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qaw Qhc Qha.
Import Qhb QfP QaB QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qbu Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qac Qaz Qfd Qe3 Qa9 Qar Qb4 QeB Qeb.
Import Qfy QaD Qbx QaT QcV Qdk Qa4 Qfp Qhy QbT Qaq Qb5.
Import Qbn Qfv QdV Qbm QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import Qdw QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 Qbs QcP QPB Q3A.
Import Q1N QfU QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QaG Qbf QW9 QUA Qwh QrT QfY QKh.
Import Qg6 QTw QNr QRr QN1 Q5d QeR Q4c Q5n Q5t Q5N.
Import Qay QaH Qpu Qgb Qhz QcZ Qbq Qbh Qvf QzR Qmj.
Import Qid QaJ QaF Qa7 QaY QaP Qn9 Qqs Ql4 QaX Qfb.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QbA QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qb1 Qa2 QcW QoL.
Import Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qe0 Qcd QD4 Qeg.
Import Qzh QEV Qgg QFn QeG Qma QFg Qkl Qwg.
Import QzG Qlo QFh QjR Qgx QoB QkZ QbV Qpd QCe Qbv.
Import QbU Qafe QacB Q8T Qbw QCS Qahc Qbe Q7S Qagg QcD Qy8.
Import QWx QGP QEI QgR Q1s Q9n Qbd Q4j QajR QXl Qar3.
Import QAg Qas9 Qasu QUB QbQ Qet QasS Qhk QKZ Q8p.
Import QaoL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q71.

Import Qsy.
Import QAx Qqi.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QaM Qbu Qlo.
Import Qpd Qao Qbv.
Import QbU Qafe QacB QCe Q8T Qbw QbV Qak.
Import QCS Qahc Qbe QkZ.
Import Q7S Qagg QcD.

Import QGP QEI.
Import Qbs QgR Q1s Q9n Qbd Qa7.
Import Q4j QajR.
Import Qy8 QWx QK6 Q7D.
Import QH1 QauD QaoL Qet QbQ.
Import Qiw Qaul Qatt.
Import QbF2 Qaaf QbA Qap.
Definition YlM {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=
YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first /\YdG s bs pl rows n bo arr tx log builder msg fence first /\ordered_message_handles s bs msg.
Lemma Ypj {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YlM s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YlM t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B(P & I & H);split;[eapply Ynw;eassumption|split;[eapply Yh2;eassumption|unfold ordered_message_handles in *;now rewrite(f_equal fst E:memory t=memory s)]].
Qed.
Theorem YbHp {F}(u t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt r:
mapped u ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->
YlM u ev rec root bs pl rows n bo arr tx log builder msg fence first ->
QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->
YlM t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mu Fr Root Sep Kind(Live & Ix & Handles)Enter Run;pose proof Enter as(vs & _ & Look & _).
set(en:=set_locals ls(dec_clock u))in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y5t \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y5t,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
assert(W:forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory u addr).
{ intros addr Away;assert(Safe:YeI body en addr).
{ destruct B as[->| ->].
- apply(YcPT en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YAI(Yh guestFn_charge_gas)en ev(Ydv[]) [64;184]addr(proj1 Mu)Ev(Yyb[]0 eq_refl) (YvH[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(YgH body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
}
pose proof(YbkW en t body r B(proj1 Mu)Run)as G.
split;[exact(Yb3K u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep G Dom End W Live)|].
pose proof Ix as((hp & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory u a).
{ intros a Hi;apply W;intros i In Eq;rewrite Eq in Hi;destruct Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Hi by(change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;lia. }
assert(Key:YdQ u bs tx Yy).
{ left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]. }
split;[exact(proj1(YcrS u t bs pl rows n bo arr tx log builder msg fence first hp Yy Ix Key H G Dom End Keep))|].
assert(Slots:forall j,j+8<=176 ->Y8(memory t)msg j=Y8(memory u)msg j).
{ intros j Off;unfold Y8;f_equal;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
Qed.
End QCX.

Module Qgf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QQX Qcf.
Import Qma Qeg.
Import Qgx QjR Qci Qbu QaM QjN.
Import Qh1 QnL QeN QO3 Qb1 QQ QQy QTa Qrq Qak QaF.
Import QbA Qhk QfY QbF2 Qaaf QCX.
Definition Yee {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
YdG s bs pl rows n bo arr tx log builder msg fence first /\ordered_message_handles s bs msg.
Lemma YYa {F}(s t:state 64 F)key f args ev cost bs pl rows n bo arr tx log builder msg fence first:
Yrh f=Some cost ->mapped s ->YG ev ->YD s ev ->
Yw5 s t key f args ->Yee s bs pl rows n bo arr tx log builder msg fence first ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Ev(vs & p & ls & sh & val & z & Args & Look & Run & ->) (Ix & Handles).
set(en:=set_locals ls(dec_clock s))in *.
assert(Transfer:Yee z bs pl rows n bo arr tx log builder msg fence first ->Yee(set_var key val(set_locals(locals s)z))bs pl rows n bo arr tx log builder msg fence first).
{ intros(Iz & Hz);split;[exact(Yh2 z(set_var key val(set_locals(locals s)z))bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)|exact Hz]. }
apply Transfer.
pose proof Ix as((hp & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _).
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as High;change(w2n ev+280<=2965299200)in High.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=scratchStart)in Lim.
assert(Frame:globals z=globals s /\forall a,w2n a+8<=w2n hp ->memory z a=memory s a).
{ unfold Yrh in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YBw en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en z ev sp val Ev Read Run)as(Gl & _ & Mem).
split;[exact Gl|intros a A;apply Mem;intro Eq;rewrite Eq,Yq in A by lia;lia].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Ywr en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl & Mem).
split;[exact Gl|intros a A;apply Mem;left;lia]. }
destruct Frame as(G & Keep);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
assert(Key:YdQ s bs tx Yy).
{ left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]. }
split;[exact(proj1(YcrS s z bs pl rows n bo arr tx log builder msg fence first hp Yy Ix Key H G Dom End Keep))|].
assert(Slots:forall j,j+8<=176 ->Y8(memory z)msg j=Y8(memory s)msg j).
{ intros j Off;unfold Y8;f_equal;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
Qed.
End Qgf.

Module QbaM.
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
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Lemma YeJz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop(blk:bool)spec item:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->
List.In spec(if blk then block_rows++[YaC]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yaj s base(record_offset spec)(Yv item) ->
YaM s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
Yaj t base(record_offset spec)(Yv item) /\YaM t stop item.
Proof.
intros(h & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaP s base)(if blk then block_rows++[YaC]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybg s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(Ya6 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
assert(OffMsg:forall i,List.In i[104;112;120;168] ->w2n(msg+n2w i)%w=w2n msg+i).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply Yq;pose proof(w2n_lt hp);lia. }
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell| |]].
+ unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In;unfold base in *;destruct blk;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- apply(YpT t hp stop q Grow);apply(Yed s t hp q R Dom Byte).
assert(O:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
intros b len a Seg[L End];pose proof Ready as(Base & W & Str & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Str b len Seg)as(_ & _ & Roof).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In.
specialize(Apart _ _ _ _ O Seg);unfold YS in Apart;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Theorem YjGO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YfC s tx(YE bs) ->YbS s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,List.In i[104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
YfC t tx(YE bs) /\YbS t bs tx.
Proof.
intros G H P Grow(hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YeJz s t bs pl rows n bo arr tx log builder msg fence first hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(YeJz s t bs pl rows n bo arr tx log builder msg fence first hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(YeJz s t bs pl rows n bo arr tx log builder msg fence first hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End QbaM.
