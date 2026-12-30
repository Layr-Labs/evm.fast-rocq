From Candidate Require Import ProofBatch0097 ProofBatch0054 ProofBatch0009 ProofBatch0000 ProofBatch0046 ProofBatch0005 ProofBatch0091 ProofBatch0057 ProofBatch0043 ProofBatch0047 ProofBatch0084 ProofBatch0080 ProofBatch0073 ProofBatch0034 ProofBatch0052 ProofBatch0089 ProofBatch0018 ProofBatch0069 ProofBatch0013 ProofBatch0062 ProofBatch0004 ProofBatch0041 ProofBatch0020 ProofBatch0030 ProofBatch0094 ProofBatch0095 ProofBatch0096 ProofBatch0076 ProofBatch0086 ProofBatch0058 ProofBatch0035 ProofBatch0001 ProofBatch0036 ProofBatch0033 ProofBatch0042 ProofBatch0066 ProofBatch0014 ProofBatch0024 ProofBatch0015 ProofBatch0049 ProofBatch0039 ProofBatch0092 ProofBatch0083 ProofBatch0063 ProofBatch0055 ProofBatch0044 ProofBatch0007 ProofBatch0028 ProofBatch0023 ProofBatch0056 ProofBatch0012 ProofBatch0051 ProofBatch0022 ProofBatch0016 ProofBatch0077 ProofBatch0003 ProofBatch0037 ProofBatch0082 ProofBatch0027 ProofBatch0045 ProofBatch0070 ProofBatch0075 ProofBatch0019 ProofBatch0067 ProofBatch0006 ProofBatch0078 ProofBatch0081 ProofBatch0090 ProofBatch0059 ProofBatch0053 ProofBatch0093 ProofBatch0065 ProofBatch0088 ProofBatch0085 ProofBatch0031 ProofBatch0038 ProofBatch0064 ProofBatch0068 ProofBatch0079 ProofBatch0026 ProofBatch0011 ProofBatch0010 ProofBatch0008 ProofBatch0025 ProofBatch0029.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.

Module QbjM.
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
Import QctO Qas QY QT QU QlY QQ Qac Qnu QaG QaR QN Qaq Qar Qvr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.


Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>YZ x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall(x y:S), (forall b len a,O b len ->YA b len a ->memory y a=memory x a) ->P x ->P y.

Theorem Yiqp(x y:S)addr val:
RM x ->mapped x ->YeR x bs 72 20 addr ->Ya x(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return val),y) ->
Own x /\P x ->Own y /\P y.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _)M Q A Mark.
pose proof Q as(hp & row & H & Slot & _).
destruct(Yoj x y bs(Yv row)val(proj1 M)Bs Slot Mark)
as(en & fin & rv & arg & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as <-.
refine(Yc0B bs tx msg fence first O BsR TxR MsgR P Carry x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
split;[left|exact T].
change(Yj(Yl en)bs 72=Word(Yv row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.

Theorem Ya3I {F}(s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall O:word 64->N->Prop,YZ s bs tx msg fence first O ->
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->
YZ t bs tx msg fence first O /\forall base,frozen O base s t.
Proof.
intros M R Q A Run O T BsR TxR MsgR.
refine(Yiqp bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR
(fun y=>forall base,frozen O base s y)_ s t key ret R M Q A Run(conj T(fun _ _ _=>eq_refl))).
intros x y W I base;exact(frozen_owned O base s x y W(I base)).
Qed.
End QbjM.

Module QcHo.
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
Import QaA QbjM Qa6Q QT QU QaOF QzN QqH QQ QaS Qcm Qnu QaG QN Qaq Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma Ydrq {F}(s t:state 64 F)low ret:
code s=Yi ->YaG low(globals s) ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaG low(globals t).
Proof.
intros C Init Run;refine(Yhk _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.

Theorem Yiqo(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first L:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YtL s bs pl rows n bo arr tx log builder msg fence first L ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
YtL t bs pl rows n bo arr tx log builder msg fence first L /\
frozen(YFn(YR bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros M RM Q A Run Ext.
pose proof(proj1 M)as Code.
pose proof(Yasj s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YFn(YR bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Ya3I s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Own & All).
pose proof(All bs)as Keep.
destruct(Ya8M s t bs pl rows n bo arr tx log builder msg fence first key ret M RM Q A Run)as(Post & _).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(Ydrq s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(YaKg s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(YaA2 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold YA in Cell;lia.
Qed.
End QcHo.

Module QctT.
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
Import Qig QlV QcH QjB QcHo QbjM QT Qah QU QQ QlC Qnu QaG QN Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YfN2(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first ws item kb:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M RM Q A Run Prefix.
pose proof(proj1 M)as Code.
pose proof(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Ya3I s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Post & All).
pose proof(All ws)as Keep.
destruct(Ya8M s t bs pl rows n bo arr tx log builder msg fence first key ret M RM Q A Run)as((stop & _ & _ & _ & Ptr & A1 & Cap & _) & _).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & _).
refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A1(conj Cap(conj Low _)))).
destruct(Ydrq s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next & N & Grow & _).
unfold Yo in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(Yh4 s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_record_pre_state_read,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(Ytb s hp item Ready b len Seg);lia.
Qed.
End QctT.

Module QbwL.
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
Import Qwh QaA QbjM QarH Qaqv Qcj QT QU QZ Qap Qaaf Qhk QdN QQ Qgf QfY QtZ QbA Qnu QaG QN Qaq Qaz Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YbFw(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
YdG t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M R Q A Run(_ & Cache & Ac & _).
set(buf:=YE bs).
pose proof(Yaqe s t bs pl rows n bo arr tx log builder msg fence first ret R Ac M Run)as Ay.
pose proof(Ya2p s t bs pl rows n bo arr tx log builder msg fence first buf ret R Cache M Run)as Cy.
destruct(Ya8M s t bs pl rows n bo arr tx log builder msg fence first
key ret M R Q A Run)as(Rt & hp & r & H & Slot & Row & Size & _).
split;[exact Rt|split;[exact Cy|split;[exact Ay|exists hp,r;auto]]].
Qed.

Theorem Yiqr(en t:state 64 HostMemory.HostMemory)target rv child bs pl rows n bo arr tx log builder msg fence first rowA rowB:
mapped en ->
Yee en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->YeR en bs 72 20 target ->
YG child ->YcZ en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),t) ->
Yee t bs pl rows n bo arr tx log builder msg fence first /\
exists a b,YcZ t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros M(Ix & Handles)Key Bk Fr(_ & (floor & Rows) & Links)Run.
pose proof(proj1 Ix)as R.
pose proof(YbFw en t target rv bs pl rows n bo arr tx log builder msg fence first M R Bk Key Run Ix)as It.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Ya3I en t target rv bs pl rows n bo arr tx log builder msg fence first M R Bk Key Run O R BsR TxR MsgR)as(_ & All).
pose proof(All bs)as Keep.
destruct(YDx en bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB R Rows(proj1 Links)(proj2 Links))as(h & H & _ & _ & Reb).
pose proof(YcgD en t bs pl rows n bo arr tx log builder msg fence first h child rowA rowB target rv M R H Fr Reb(proj1 Links)(proj2 Links)Key Run)as New.
pose proof R as(hp & _ & _ & _ & Hp & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
assert(W:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory en)msg off).
{ intros off Fit;unfold Y8;apply f_equal;apply Keep;split.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold Qaaf.ordered_message_handles;rewrite !W by lia;exact Handles]|].
destruct Fr as(F & B & Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exists rowA,rowB;split;[exact(proj1 It)|split;[exists h;exact New|]].
assert(High:forall off,off<=176 ->Y8(memory t)child off=Y8(memory en)child off).
{ intros off Bound;unfold Y8;apply f_equal.
apply(YazT en t bs pl rows n bo arr tx log builder msg fence first rv R M Run).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia. }
unfold Ybf;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
End QbwL.

Module QctU.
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
Import QcHo Qbpm QaV2 QT Qa2 QU QaOF Qqa Qp7 QaD Qj8 QQ QhJ Qnu QaG QN Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma Yiqn {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(Yh guestFn_record_pre_state_read,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbD _ _(@Yms F key) (Yh guestFn_record_pre_state_read)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem YfN3(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo L:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M RM Q A Run Before After Rows.
pose proof(proj1 M)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof RM as(hp & _ & _ & _ & H & _).
pose proof(YdjQ s t bs tx msg fence first _ hp ret RM M Run H)as Mutable.
destruct(Yiqo s t key ret bs pl rows n bo arr tx log builder msg fence first L
M RM Q A Run Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(Yc7 s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(Ydrq s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next & Ptr & Grow & _).
pose proof(Yc7 t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(YakP s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yiqn s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YA in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YA in Cell;lia|].
exists log,YH;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(YaA2 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold YA in Cell;lia.
Qed.
End QctU.

Module QbX3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import QaA Qkh QDj QctT QcHo QbjM QbwL QctU QaBH Qaf6 QWp Qb9 Qbrr Qaqv Qaia Qas QY QT QU QZ Qap QaD QQ Qh5 Qnu QaG QN QkW Ql2 Qet Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Yiqt(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yb1 s t bs tx msg fence first.
Proof.
intros M RM Q A Run X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X RM RX)as Tables.
apply(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Ya3I s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)).
Qed.

Theorem deploy_mark(en z:state 64 HostMemory.HostMemory)ret o ev rec a bs pl rows n bo arr tx log buf address msg fence first lo target:
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
mapped en ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
Ya en(strlit "addr")target ->YeR en bs 72 20 target ->
C en ->evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return ret),z) ->
Yb1 en z bs tx msg fence first /\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros builder C M Before After Fr Fit Clear Addr Kb
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga)Run.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(Yiqr en z target ret ev bs pl rows n bo arr tx log builder msg fence first aa ak
M Ix Addr Kb Fr Linked Run)as(Iz & aa' & ak' & Lz).
pose proof(Yiqt en z target ret bs pl rows n bo arr tx log builder msg fence first M RM Kb Addr Run)as Own.
assert(R:YeG en z bs tx msg fence first).
{ intros owns Rx;exists owns;split;[|auto].
exact(Own owns Rx). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;apply(YazT en z bs pl rows n bo arr tx log builder msg fence first ret RM M Run).
change(w2n Yy)with scratchStart;lia. }
destruct(proj2(YePi bs pl rows n bo arr tx log builder msg fence first en z ret
RM(proj1(proj1 Iz))M Run)Ord Links)as(W & Rest).
split;[exact Own|split;[exact High|]].
pose proof(proj1(YaiP en z bs pl rows n bo arr tx log builder msg fence first ret RM M Run))as Keep.
assert(Keys:forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals z)k=FLOOKUP(globals en)k).
{ intros k I;apply Keep;unfold Ywm;cbn[List.map List.In];destruct I as[->|[->|[->| ->]]];tauto. }
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Keep by(unfold Ywm;cbn[List.map List.In];tauto);exact Sp. }
split.
- split.
+ split;[exact(YpL o en z _ _ _ _ _ Reg R)|].
refine(YaoA en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+ split.
2:{ refine(conj(conj Iz Rest)(YpA o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa',ak';exact Lz];split.
* intros L I;exact(YfN3 en z target ret bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L
M RM Kb Addr Run Before After(Rows L I)).
* intros ws item key I.
exact(YfN2 en z target ret bs pl rows n bo arr tx log builder msg fence first ws item key
M RM Kb Addr Run(Cache _ _ _ I)).
- split.
+ refine(Yio en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yj;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold Ymm in Off.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(Ydrq en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold Yo in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End QbX3.

Module Qcaw.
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
Import QvL Qxk QT Qah QajP Qtg Qau Qax Qan Qaj QaL Qavr Qs1 Qbi QaV Qa0 Qee Qff QQ QN5 Qcs Qai QaLa Qaf QfO Qao QJ Qj6 QbG Qaa QN Qau7 QG QakR Qad Qam Qfs QaMh Qae Qw3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Local Abbreviation root_tail:=(match root_read with DecCall _ _ _ _ q=>q|_=>panLang.Skip end).
Lemma YkT4 {F}(s u:state 64 F):
code s=Yi ->reached root_read s Yvd u ->
FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(YfjV YGl YbdD s u Yvd(proj1 decode_sources)eq_refl eq_refl eq_refl C At eq_refl)as(m & Visit & Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(Ya5 _ _ _ _ Visit)as[(Bad & _)|(q & v & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")]root_tail)s q v)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & _)end.
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YaLW,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
exact(YefR _ _ _(proj1 predecode_key_checks)_ _ _ _(YSE _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks) (set_locals ls(dec_clock s))m YbdD C Tail eq_refl)C(proj2 predecode_key_checks)).
- pose proof(YaT _ _(proj1 decoder_spine_checks)root_tail _ _ _(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))eq_refl Tail)as Bad;discriminate Bad.
Qed.

Theorem YkUg {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root_read en ->
reached root_read en p s ->YJ p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YN _ _(proj1 M)_ _ All)as C.
pose proof(YhqI en s p args(YN _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y5Z _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YmM 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Yd7k start s M Base All)as(out & Out & Fit).
destruct(YbQs start s YI0 M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n YF<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YalT=Some vs)in A;cbn[YalT extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Yazs entry t Yc3 Yc2 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YxZ,Yh8,YnM;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.

Theorem Yc64 input ctxt s0 k st last rv nib addr base sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root_read st ->
scratchStart<=w2n addr ->Yo st base ->w2n base<=w2n Yy ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)YaD=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(root_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
apply(YC4 st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold YcFX in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+ refine(YkUg start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow(Yij addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(Yn _ _ _ _ _ _ Root Visit)as All;assert(Lane:=Yb1o start u site xs _ ls rt M Base All Here Enter).
assert(Mark:YGl site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Y5Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mark)as ->.
pose proof(YwH _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Yhqy start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp & fp & sc & Ptr & Ord & _).
assert(Arenas:YbdF(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_ & S);rewrite(YkT4 st u C At),Sp in S;injection S as <-;exact Cap. }
assert(Fields:YbXp(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YN _ _(proj1 M)_ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YbIn start u field_state Yvd xs _ ls rt i e val(proj1 M)
(YZB input ctxt s0 k D)All Here Enter Seen Read). }
unfold Yl7 in *;rewrite(YckE start u t Yvd xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yam YaD Yd6w(proj1 witness_nibble_key_sr)_ _ _ _ C(proj2 witness_nibble_key_sr)At))as G.
apply(YhqS st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qcaw.

Module Qbdu.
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
Import QaA QcH QjB Qavd Qbt5 QaBF Qaf6 QSD QKJ Qb9 Qas QY Qqa Qp7 QZ Qap QFC QaE QbQ QaD Qj8 QhE QaVX Qkl Qnq QQd QdL QlC Qcf QbA Qbf QN Qaq QaO Qad Qeu Qbm Qng QaT Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Definition YcdO:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr";"bs";"ts";"ws";"journal_n";"journal";"journal_cap"].
Local Ltac window_key := unfold YcdO;cbn[List.map List.In];tauto.
Record window_output {F}(x z:state 64 F)(hp stop low rec:word 64):Prop:={
window_old : Yo x hp;
window_new : Yo z stop;
window_aligned : aligned 3 stop;
window_span : w2n hp<=w2n stop<=w2n Yy;
window_globals : forall k,List.In k YcdO ->FLOOKUP(globals z)k=FLOOKUP(globals x)k;
window_domain : memaddrs z=memaddrs x;
window_byte : be z=be x;
window_low : forall a,w2n low<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a;
window_high : forall a,w2n rec<=w2n a ->memory z a=memory x a
}.

Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YG ev)(Gap:w2n rec+104<=w2n ev).

Lemma Yfi0 i:i<=232 ->Yj z ev i=Yj x ev i.
Proof.
intros Bound;unfold Yj;apply(window_high _ _ _ _ _ _ Out).
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YlMW(s:state 64 F):
forall a,w2n rec<=w2n a ->
cellP x ev rec a(memory s a) ->Yab x ev ->Y7 x ->
cellP z ev rec a(memory s a) /\Yab z ev /\Y7 z /\record_words x z rec.
Proof.
intros a LevelA(Stack & Bank & Cell)Buffer(h & fp & sp & (H & Fp & Sp) & L & _ & A & B & C & _ & Al & Als).
pose proof(Yc7 x hp h(window_old _ _ _ _ _ _ Out)H)as Eq;subst h.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
assert(Level:scratchStart<=w2n rec).
{ destruct Stack as((V & R & _) & _ & e & r & E & T & _ & Low & _).
unfold YD in V,E;rewrite R in T;now injection T as <-. }
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)
by(intros;apply(window_high _ _ _ _ _ _ Out);lia).
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k I;apply G;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];window_key. }
split.
- split;[exact(YIs x z ev rec Fr Gap Keys High Stack)|].
split;[intros b cap;rewrite !Yfi0 by lia;exact(Bank b cap)|].
rewrite <-Cell;exact(High a LevelA).
- split.
+ unfold Yab,Y8 in Buffer|-*;pose proof Yfi0 as Slots;unfold Yj in Slots;rewrite !Slots by lia.
rewrite G by window_key;exact Buffer.
+ split.
* exists stop,fp,sp;split.
-- unfold YaL;rewrite(G(strlit "frame_mem_ptr")ltac:(window_key)),(G(strlit "scratch_ptr")ltac:(window_key)).
exact(conj(window_new _ _ _ _ _ _ Out)(conj Fp Sp)).
-- pose proof(window_span _ _ _ _ _ _ Out)as Span;change(w2n Yy)with scratchStart in Span.
exact(conj(N.le_trans _ _ _ L(proj1 Span))(conj(proj2 Span)(conj A(conj B(conj C(conj(window_aligned _ _ _ _ _ _ Out)(conj Al Als))))))).
* intros i I;unfold Yj;apply High;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Fresh.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(St:Ya0 z ev rec)
(Floor:w2n low<=w2n bs).

Lemma YhpB(Q:word 64->Prop):
(forall a,Q a ->memory z a=memory x a) ->YaPe x z ev rec hp Q.
Proof.
intros Keep.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
refine(conj St(conj(G(strlit "bs")ltac:(window_key))(conj(G(strlit "ts")ltac:(window_key))(conj Keep(conj _ _))))).
- intros i I;apply(Yfi0 x z hp stop ev rec low Out Fr Gap);lia.
- exists stop;exact(conj(window_new _ _ _ _ _ _ Out)(conj(window_aligned _ _ _ _ _ _ Out)(window_span _ _ _ _ _ _ Out))).
Qed.

Lemma YlMO old fresh warm:
Yf5 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory z a=memory x a.
Proof.
intros L a Cell.
exact(window_low _ _ _ _ _ _ Out a(N.le_trans _ _ _ Floor
(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.

Lemma window_rows address lo L:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
Ybs z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L.
Proof.
intros Before After Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof(Yc7 x hp h(window_old _ _ _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(Ybue x z ev rec bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After(window_domain _ _ _ _ _ _ Out)(window_byte _ _ _ _ _ _ Out)_(YhpB _ _)).
- intros k I;apply(window_globals _ _ _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];unfold journal_key;window_key.
- pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];apply(window_low _ _ _ _ _ _ Out);
try solve[unfold YA in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(Ycu x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold YA in Cell;unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Fresh.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YG ev)(St:Ya0 z ev rec)
(Floor:w2n low<=w2n bs).

Lemma YlML ws item kb:
w2n low<=w2n ws ->
YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbB z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low((h & H & _ & _ & Base & Ready) & Clear & Buf & q & old & fresh & warm & L & Sep).
pose proof(Yc7 x hp h(window_old _ _ _ _ _ _ Out)H)as E;subst h.
pose proof(Yc7 x hp q(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst q.
destruct Out as[P T Al Span G D B Mem High].
split.
- exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yh4 x z hp stop ws item Ready(proj1 Span) (G(strlit "ws")ltac:(window_key))D B _).
intros b len a R C.
destruct(Ykw x hp ws item Base Ready b len R)as(_ & _ & End).
unfold YA in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(Ytb x hp item Re b len Seg);lia.
- refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;split;[|exact Sep].
refine(Yqk x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L T Al Span
(G(strlit "bs")ltac:(window_key))(G(strlit "ts")ltac:(window_key))D B _).
intros a A;exact(Mem a(N.le_trans _ _ _ Floor(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A))
(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
Qed.

End Fresh.
Section Fresh.
Context(x z:state 64 HostMemory.HostMemory)(hp stop ev rec low:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(St:Ya0 z ev rec)
(Floor:w2n low<=w2n bs).

Local Abbreviation Tables:=(fun y:state 64 HostMemory.HostMemory=>YjB bs pl rows n bo arr tx log buf msg fence first y).

Lemma YlMY:
Tables x ->Yjt x bs pl rows n bo arr tx log builder msg fence first ev ->
Tables z /\Yjt z bs pl rows n bo arr tx log builder msg fence first ev /\
Yb1 x z bs tx msg fence first /\Yk1 x z ev msg.
Proof.
intros(Ix & Order & Stg & Cr) (a & b & Linked).
destruct(YzW x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(h & old & fresh & warm & L & _).
pose proof(Yc7 x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
pose proof(YlMO x z hp stop rec low bs pl rows n bo arr tx log buf msg fence first Out Floor old fresh warm L)as Keep.
pose proof(window_domain _ _ _ _ _ _ Out)as D;pose proof(window_byte _ _ _ _ _ _ Out)as B.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
pose proof(window_span _ _ _ _ _ _ Out)as Span.
pose proof(window_new _ _ _ _ _ _ Out)as P.
assert(Foot:YaPe x z ev rec hp(YhQ bs tx msg((old++fresh)++warm))).
{ eapply YhpB;eassumption. }
destruct(YeGY x z ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm
(conj L Ix)Linked D B Foot)as((_ & It) & Link).
pose proof L as(H & _ & _ & BT & TF & FM & Top & FH & _ & _ & _ & Tx & _).
split.
- split;[exact It|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
split.
+ apply(Yhg x z tx Order);intros spec I;specialize(Fit spec I).
apply Keep;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ assert(Post:forall spec,List.In spec tx_rows ->YfH x tx spec ->YfH z tx spec).
{ intros spec I(q & row & Q & Slot & Row).
pose proof(Yc7 x hp q H Q)as E;subst q.
destruct(Ybg x tx _ _ spec Tx I)as(_ & item & _ & _ & ((Dom & _) & _)).
destruct(YbWo x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
false spec row L I(Fit spec I)(conj Dom Slot)Row(proj1 Span)D B
(fun c C=>Keep c(YcW5 bs tx msg old fresh warm c C)))as((_ & Slt) & R).
exists stop,row;auto. }
split;[refine(Post _ _ Stg)|refine(Post _ _ Cr)];cbn[tx_rows List.In];auto 10.
- split;[exists a,b;exact Link|].
split.
+ exact(YXT x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P
(window_aligned _ _ _ _ _ _ Out)Span(G(strlit "bs")ltac:(window_key)) (G(strlit "ts")ltac:(window_key))D B Keep).
+ split.
* apply Keep;right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* intros c High;apply(window_high _ _ _ _ _ _ Out);pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;lia.
Qed.
End Fresh.
End Qbdu.

Module QbjN.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QbP Qcaw Qbdu QcA QT Qa2 Qau QTI Qan QdK Qaj Qdw QfE QQ Qcs Qab Qai QhJ Qaf Qao QJ Qcm QNg QN QG QakR Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Example sr_scratch_check:arena_check YbGu(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ye9G {F}(s t:state 64 F)sp v:
mapped s ->Yll sp(globals s) ->evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->Yll sp(globals t).
Proof.
intros M Sp Run.
pose proof(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)Ya35 Yaq9(YaVj sp))as Env.
exact(Yp8 _(YSw sp)_ Env _ sr_scratch_check s t _ M Sp Run Logic.I).
Qed.


Definition Yb9I:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"bs";"ts";"ws";"journal_n";"journal";"journal_cap"].
Example root_keys_check:
List.forallb(fun k=>call_global_check k(enabled(YEu k))root_read)Yb9I=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ya8T input ctxt initial k en last lower(bs hp nib sp rec:word 64)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start root_read en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock last ->
Yo en hp ->aligned 3 hp ->w2n bs<=w2n hp<=w2n Yy ->
w2n YF<=w2n bs ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(root_read,en)=(Some(panSem.Return ret),last) ->
scratchStart<=w2n sp ->w2n sp<=w2n rec ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
exists next,window_output en last hp next bs rec.
Proof.
intros D start At Earlier Saved Low Ptr Al(Room & Hi)Sponge Nib Below Run LowSp Le Sp.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(Qau.Yad _ _ _ D)as Base.
pose proof(YN _ _(proj1 Map)_ _ At)as Code.
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Lo Fit;apply(YC4 en last a ret Code);[|exact Run].
exact(YDn input ctxt initial k en last hp nib a lower ret
D At Ptr Hi Fit Nib ltac:(lia)ltac:(lia)Earlier Saved Run Low). }
destruct(Yhk root_read en last(w2n hp)ret Code
eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Init:Yf4 en).
{ exists hp;split;[exact Ptr|unfold YsP].
assert(Source:sourceBase<=w2n YF)by(vm_compute;discriminate).
split;[lia|exact(conj Hi Al)]. }
destruct(Yvw QG.entry_call start 0(proj1 Map)Base
(YuT start Map Base)(root_read,en)At eq_refl _ _ Run
Logic.I(N.le_0_l _)Init)as(other & PtrAfter & _ & _ & Align).
unfold Yo in H;rewrite H in PtrAfter;injection PtrAfter as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exists next;constructor;try assumption.
- intros name I.
assert(Cases:List.In name Yb9I \/name=strlit "scratch_ptr").
{ unfold YcdO in I;unfold Yb9I;cbn[List.map List.In]in I|-*;intuition congruence. }
destruct Cases as[Key| ->].
+ pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbD _ _(@Yms _ name)root_read(All name Key)en last _ Code Run).
+ rewrite Sp;exact(Ye9G en last sp ret(path_mapped _ _ _ _ Map At)Sp Run).
- intros a Above;refine(Yc64 input ctxt initial k en last ret nib a hp sp lower D At
ltac:(lia)Ptr Hi Sp ltac:(lia)Earlier Saved Low Nib _ Run).
change(w2n Yy)with scratchStart in Hi;lia.
Qed.
End QbjN.

Module QbX4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj Qf3 Qaf6 QWp Qb9 QbjN Qvg Qbdu QDP Qas QT Qan Qap QaD Qlj Qai Qcf QJ QaW Qaa QN QkW QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Theorem root_paid input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
Yb1 en z bs tx msg fence first /\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga)Run.
destruct Layout as(ws & item & items & Work & _ & Placed & _ & Original & _).
pose proof(YkR o ws bs item(proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(YjS input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(Ya8T input ctxt s0 k en z lower ws hp nib sp rec ret D(Yn _ _ _ _ _ _ Sys Visit)
U P ltac:(lia)H Al ltac:(lia)Front Now Below Run Low Cap Sp)as(stop & Out).
assert(Level:w2n rec<=w2n a)by exact(proj1(proj2(proj2 Clear))).
destruct(YlMW en z hp stop ev rec ws Out Fr Fit o a Level Cell Buf Ga)as(CellZ & Bz & Az & Wz).
assert(St:Ya0 z ev rec)by exact(proj1(proj1 CellZ)).
destruct(YlMY en z hp stop ev rec ws bs pl rows n bo arr tx log buf msg fence first Out Fr Fit St Floor Tables Links)
as(Tz & Lz & Res & Fields).
split;[exact Res|split;[exact(window_high _ _ _ _ _ _ Out)|]].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(YpL o en z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(YpA o en z ev msg Target Fields))).
split.
+ intros L Seed.
exact(window_rows en z hp stop ev rec ws bs pl rows n bo arr tx log buf msg fence first Out Fr Fit St Floor
address lo L Before After(Rows L Seed)).
+ intros w q key K.
destruct(live_cache_unique o ws item w q(proj1 Original)(proj1 K))as(-> & ->).
exact(YlML en z hp stop rec ws bs pl rows n bo arr tx log buf msg fence first Out Floor ws item key
(N.le_refl _) (Cache ws item key K)).
Qed.
End QbX4.

Module QduC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa07 QT QU QmM Qbp QJ Qac Qe4 QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.


Lemma YfNZ root(start s t:S)g e tail v:
reached root start(Seq(If g(panLang.Return e)panLang.Skip)tail)s ->
evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->
Yl t=Yl s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return v),t)).
Proof.
intros At Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:W;try discriminate Run.
destruct(negb _)eqn:Zero in Run.
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body]in Run;destruct(eval s _)as[x|]in Run;try discriminate Run;destruct(_ <=? 32)in Run;try discriminate Run;injection Run as _ <-;left;reflexivity.
- right;split;[|exact Run].
eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity].
Qed.

Theorem YiqA root(start s t:S)key v:
reached root start deploy_checks s ->code s=Yi ->Ya s(strlit "addr")key ->
evaluate(deploy_checks,s)=(Some(panSem.Return v),t) ->
Yl t=Yl s \/
exists x y rv,reached root start(Yh guestFn_account_has_storage)x /\
Yl x=Yl s /\Ya x(strlit "addr")key /\
evaluate(Yh guestFn_account_has_storage,x)=(Some(panSem.Return rv),y) /\
Yl t=Yl y.
Proof.
intros At C K Run.
cbn[deploy_checks Yh body guestFn_account_deployable]in At,Run.
destruct(YfNZ _ _ _ _ _ _ _ _ At Run)as[Early|(Site & Rest)];[left;exact Early|].
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Rest)
as(vs & b & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Frame & _).
assert(D:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(YZc(set_locals ls(dec_clock s))mid _ C Get)as Eq.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(U:Ya u(strlit "addr")key)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(YfNZ _ _ _ _ _ _ _ _ Post Tail)as[Early|(Next & Hs)];[left;exact(eq_trans Frame(eq_trans Early Eq))|].
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Hs)
as(args & pc & bindings & sh & rv & y & fin & Args & Look & To & Storage & _ & End & Final & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite U in Args;injection Args as <-.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
assert(Fn:FLOOKUP Yi(strlit "account_has_storage")=Some([(strlit "addr",One)],(Yh guestFn_account_has_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
right;eexists;exists y,rv;refine(conj To(conj Eq(conj eq_refl(conj Storage _)))).
rewrite Frame,Final.
lazymatch type of End with evaluate(?q,?st)=_=>exact(YIJ q eq_refl st fin _(eq_trans(evaluate_code_invariant _ _ _ _ Storage)Cu)End)end.
Qed.
End QduC.

Module QduD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaB QT QU Qs5 Qbp QJ Qac Qe4 Qbs QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.



Definition storage_guard(g h e:exp 64):=If g(If h(panLang.Return e)panLang.Skip)panLang.Skip.
Lemma YhbO(s t:S)g h e r:
evaluate(storage_guard g h e,s)=(r,t) ->
match r with None=>t=s|Some(panSem.Return _)=>Yl t=Yl s|_=>True end.
Proof.
unfold storage_guard;intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try(injection E as <- <-;exact I).
destruct(negb _)in E;[|injection E as <- <-;reflexivity].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s h)as[[[u]| |]|];try(injection E as <- <-;exact I).
destruct(negb _)in E;[|injection E as <- <-;reflexivity].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)in E;[destruct(_ <=? 32)in E|];injection E as <- <-;first[reflexivity|exact I].
Qed.

Lemma YhbP root(start s t:S)g h e tail v:
reached root start(Seq(storage_guard g h e)tail)s ->
evaluate(Seq(storage_guard g h e)tail,s)=(Some(panSem.Return v),t) ->
Yl t=Yl s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return v),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_guard g h e,s))as[[r|]u]eqn:G in Run.
- injection Run as -> ->;left;exact(YhbO _ _ _ _ _ _ G).
- pose proof(YhbO _ _ _ _ _ _ G)as Eq;change(u=s)in Eq;subst u.
right;split;[eapply reached_child;[exact At|apply seq_right_run;exact G]|exact Run].
Qed.

Definition YdZI:=match Yh guestFn_account_has_storage with
|DecCall _ _ _ _(Seq _(Seq _(Seq _ tail)))=>tail|_=>panLang.Skip end.

Theorem YlmI root(start s t:S)key v:
reached root start(Yh guestFn_account_has_storage)s ->code s=Yi ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_account_has_storage,s)=(Some(panSem.Return v),t) ->
Yl t=Yl s \/
exists x y,reached root start YdZI x /\Yl x=Yl s /\Ya x(strlit "addr")key /\
evaluate(YdZI,x)=(Some(panSem.Return v),y) /\Yl t=Yl y.
Proof.
intros At C K Run.
cbn[Yh body guestFn_account_has_storage]in At,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & b & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Frame & _).
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(YAJ(set_locals ls(dec_clock s))mid _ C Get)as Eq.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(U:Ya u(strlit "addr")key)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(YhbP _ _ _ _ _ _ _ _ _ Post Tail)as[Early|(Next & Hs)];[left;exact(eq_trans Frame(eq_trans Early Eq))|].
lazymatch type of Hs with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl Hs)as(x & Lookup & Rest)end.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
destruct(YcW u x(Some(strlit "m")) (strlit "htab_get")_ Lookup)
as(pc & ll & sh & rv & y & (args & _ & Look & _) & Read & Exit & Loc).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu D Look)as ->.
assert(Fx:Yl x=Yl s)by exact(eq_trans Exit(eq_trans(YAJ(set_locals ll(dec_clock u))y _ Cu Read)Eq)).
lazymatch type of Rest with evaluate(?q,_)=_=>assert(Reach:reached root start q x)by(eapply reached_child;[exact Next|apply seq_right_run;exact Lookup])end.
destruct(YhbP _ _ _ _ _ _ _ _ _ Reach Rest)as[Early|(Miss & Body)];[left;exact(eq_trans Frame(eq_trans Early Fx))|].
right;exists x,last;refine(conj Miss(conj Fx(conj _(conj Body Frame)))).
unfold Ya;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;exact U.
Qed.
End QduD.

Module Qbdv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaB Qa07 QduC QduD QT QU QmM Qbp QJ Qac Qe4 Qbs QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.




Definition YcCP:=match YdZI with Seq _ tail=>tail|_=>panLang.Skip end.

Lemma Ylnn root(start s t:S)v:
reached root start YcCP s ->code s=Yi ->
evaluate(YcCP,s)=(Some(panSem.Return v),t) ->
exists x y rv,reached root start(Yh guestFn_ws_storage_root_of)x /\
Yl x=Yl s /\evaluate(Yh guestFn_ws_storage_root_of,x)=(Some(panSem.Return rv),y) /\
Yl t=Yl y.
Proof.
intros At C Run.
cbn[YcCP YdZI Yh body guestFn_account_has_storage]in At,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & b & ls & rt & val & mid & last & A & L & Site & Get & _ & Tail & Frame & _).
assert(D:FLOOKUP Yi(strlit "ws_account_has_storage")=Some([(strlit "addr",One)],(Yh guestFn_ws_account_has_storage,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
assert(Fm:Yl t=Yl mid).
{ rewrite Frame;lazymatch type of Tail with evaluate(?q,?st)=_=>exact(YIJ q eq_refl st last _(eq_trans(evaluate_code_invariant _ _ _ _ Get)C)Tail)end. }
cbn[Yh body guestFn_ws_account_has_storage]in Site,Get.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Get)
as(args & pc & bindings & sh & rv & y & fin & Args & Look & To & Storage & Post & End & Final & _).
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists;exists y,rv;refine(conj To(conj eq_refl(conj Storage _))).
rewrite Fm,Final.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Post End)
as(aa & bb & ll & rr & res & z & stop & _ & Lookup & _ & Compare & _ & Rest & Exit & _).
assert(Cy:code y=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Storage)C).
assert(Eq:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Eq Lookup)as ->.
rewrite Exit;transitivity(Yl z).
- lazymatch type of Rest with evaluate(?q,?st)=_=>exact(YIJ q eq_refl st stop _(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Cy)Rest)end.
- lazymatch type of Compare with evaluate(_,?st)=_=>exact(YZc st z _ Cy Compare)end.
Qed.

Local Abbreviation mark_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem YamE root(start s t:S)key v:
reached root start deploy_checks s ->code s=Yi ->Ya s(strlit "addr")key ->
evaluate(deploy_checks,s)=(Some(panSem.Return v),t) ->
Yl t=Yl s \/
exists x y a b r q,
reached root start(Yh guestFn_record_pre_state_read)x /\
Yl x=Yl s /\Ya x(strlit "addr")key /\
evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return r),y) /\
reached root start(Yh guestFn_ws_storage_root_of)a /\
Yl a=Yl y /\
evaluate(Yh guestFn_ws_storage_root_of,a)=(Some(panSem.Return q),b) /\
Yl t=Yl b.
Proof.
intros At C K Run.
destruct(YiqA _ _ _ _ _ _ At C K Run)as[Same|(u & z & rv & To & Eu & Ku & Lookup & Ez)];[now left|].
assert(Cu:code u=Yi)by exact(eq_trans(f_equal(@code 64 HostMemory.HostMemory)Eu)C).
destruct(YlmI _ _ _ _ _ _ To Cu Ku Lookup)as[Same|(m & n & Site & Em & Km & Miss & En)].
{ left;exact(eq_trans Ez(eq_trans Same Eu)). }
change(reached root start(Seq mark_call YcCP)m)in Site.
destruct(YaB mark_call YcCP m n rv eq_refl Miss)as(before & Mark & End).
assert(Visit:reached root start YcCP before)by(eapply reached_child;[exact Site|apply seq_right_run;exact Mark]).
assert(Cm:code m=Yi)by exact(eq_trans(f_equal(@code 64 HostMemory.HostMemory)Em)Cu).
destruct(Ylnn _ _ _ _ _ Visit(eq_trans(evaluate_code_invariant _ _ _ _ Mark)Cm)End)
as(a & b & q & Hit & Start & Body & Exit).
destruct(YcW m before None _ _ Mark)as(pc & l & sh & r & y & (vs & Args & LookupM & Tick) & Write & Out & Loc).
assert(Enter:QJ.entry_call m(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite Km in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in LookupM;rewrite Cm,Fn in LookupM;destruct(_ && _)%bool in LookupM;[injection LookupM as <- <- <-|discriminate LookupM].
lazymatch type of Write with evaluate(_,?x)=_=>right;exists x,y,a,b,r,q end.
refine(conj _(conj(eq_trans Em Eu)(conj eq_refl(conj Write(conj Hit(conj(eq_trans Start Out)(conj Body(eq_trans Ez(eq_trans En Exit))))))))).
eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|eapply called_run;exact Enter].
Qed.
End Qbdv.

Module Qcax.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QDj QciO Qa5x QPY QZi QaV9 QbX3 QaeS QWp QarQ QKJ QbX4 Qvg Qbdv Qas QY QT QU Qke Qb8 Qan Qap QaD QQ QOR Qab Qai QJ Qac Qag Qaa QaR QN QG Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition YeiQ(post last:S)ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\Ya z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec(ev+n2w 112)%w z /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\
(exists owns,YZ z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem YgK5 input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
YfCy s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
YeiQ post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>YZ u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I & H & Keep).
refine(conj(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(YgR a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La & Ra & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YPc x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End)))))))).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qcax.

Module Q0F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDj QPW QaEf Qa4m Qci Qxq QjN QT QU QaK Qbu Qgx QLv QFp Qaof QQu QaM QQ Qbp QaH QJ Qac Qag QiU QN Qay QRJ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import QUu Q7p QWA Qke QCD Qab Qam Qbg QLy.
Definition creation_args second := if second:bool then Yeku else create_args.
Definition YBE second :=
DecCall(strlit "started")One(strlit "generic_create")(creation_args second)QCD.after_started.
Definition creation_body second :=
Yh(if second:bool then guestFn_op_create2 else guestFn_op_create).

Definition YZf(u en mid t:S)r :=
(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\
evaluate(Yby,en)=(r,mid) /\Yl t=Yl mid) \/
(exists v w,evaluate(Yby,en)=(Some(panSem.Return v),mid) /\
evaluate(QCD.after_started,set_var(strlit "started")v(set_locals(locals u)mid))=(r,w) /\
Yl t=Yl w).

Definition creation_trace(h t:S)second(r:option(result 64)):Prop:=
(exists ex,evaluate(creation_prefix second,h)=(Some(Exception(strlit "EvmErr")ex),t)) \/
exists pre u ls rt mid,
evaluate(creation_prefix second,h)=(None,pre) /\Yx pre=Yx u /\
caller_path YiY(YBE second)u(creation_body second)h /\
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt /\
reached(creation_body second)h Yby(set_locals ls(dec_clock u)) /\
YZf u(set_locals ls(dec_clock u))mid t r.

Lemma YO0(h t:S)second r:
mapped h ->
(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(creation_body second,h)=(r,t) ->creation_trace h t second r.
Proof.
intros M Shape Run;unfold creation_trace.
set(target:=YBE second).
assert(Cut:prefix_target YiY[] (creation_body second)=Some target)
by(destruct second;[exact create2_cut|exact Yau3]).
enough((exists ex,evaluate(creation_prefix second,h)=(Some(Exception(strlit "EvmErr")ex),t)) \/
exists u last,caller_path YiY target u(creation_body second)h /\
reached(creation_body second)h target u /\evaluate(target,u)=(r,last))
as[Early|(u & last & Path & Site & Bind)];[now left| |].
- right;destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
unfold target,YBE in Bind,Site.
assert(Body:forall b ls rt,QJ.entry_call u(strlit "generic_create")(creation_args second)b ls rt ->b=Yby).
{ intros b ls rt(vs & _ & Look & _);exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)YbWT Look). }
destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(QWA.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & mid & val & w & E & G & _ & _ & Tail & SF).
pose proof(Body _ _ _ E)as ->.
exists pre,u,ls,rt,mid;refine(conj Exec(conj Data(conj Path(conj E(conj _ _))))).
* exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ E)).
* right;exists val,w;exact(conj G(conj Tail(eq_trans Exit SF))).
+ destruct(QWA.Ya3w _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & mid & E & Cases).
pose proof(Body _ _ _ E)as ->.
exists pre,u,ls,rt,mid;refine(conj Exec(conj Data(conj Path(conj E(conj _ _))))).
* exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ E)).
* destruct Cases as[(G & SF)|(val & w & G & _ & _ & Tail & SF)].
-- left;exists ex;exact(conj eq_refl(conj G(eq_trans Exit SF))).
-- right;exists val,w;exact(conj G(conj Tail(eq_trans Exit SF))).
- destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
+ destruct(YCt _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
End Q0F.

Module Qbih.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qd6 Qbe Qh1 Qaa3 QDj QaDU QPb QKJ Qaqy QaHz QR9 QWK QaAo Qxq Qxl QY QT Qnv Qel QcK QZ Qap QbV Qbu QbQ QhE QTs QFp Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab Q3J Qao QJ Qbv Qag QbA Qj6 QN Qam Qaw.
Import Q6R QUu QahJ Q7p.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Import QLy.

 
Definition fills_output(k:mlstring) (size:word 64)f(args:list(exp 64)):bool:=
match args with
|[_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 32) &&bool_decide(f=strlit "u256_to_be32")
|[_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_contract_address")
|[_;_;_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.

Definition output_pair k size f args tail:prog 64:=
DecCall k One(strlit "alloc")[panLang.Const size](Seq(panLang.Call(Some(None,None))f args)tail).

Definition YadJ second f :=
(Yx1 f &&negb(Ydv YhZ f)) ||Yacu f ||
(bool_decide(f=strlit "extend_memory") ||(negb second &&bool_decide(f=strlit "get_account"))).

Fixpoint pair_store second(fuel:nat) (q:prog 64):bool:=
YqI q ||
match fuel,q with
|S n,DecCall k One g[panLang.Const size] (Seq(panLang.Call(Some(None,None))f args)tail)=>
bool_decide(g=strlit "alloc") &&fills_output k size f args &&
Yj7(pair_store second n)(effect_function(YadJ second)5)tail
|_,_=>false end.

Lemma YePV second:
Yj7(pair_store second 2)(effect_function(YadJ second)5)(creation_prefix second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.

Lemma YbLL second n q:
pair_store second n q=true ->YqI q=false ->
exists fuel k size f args tail,n=S fuel /\q=output_pair k size f args tail /\
fills_output k size f args=true /\
Yj7(pair_store second fuel)(effect_function(YadJ second)5)tail=true.
Proof.
destruct n as[|n];cbn[pair_store];intros H Off;rewrite Off in H;[discriminate H|].
cbn[orb]in H.
repeat match type of H with context[match ?u with _=>_ end]=>destruct u;try discriminate H end.
apply andb_true_iff in H as[Both Check];apply andb_true_iff in Both as[Name Fill].
apply bool_decide_spec in Name;subst.
do 6 eexists;split;[reflexivity|split;[reflexivity|auto]].
Qed.
End Qbih.

Module Qaxv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qd6 Qbe Qh1 Qaa3 QDj QaDU QPb QKJ Qaqy QaHz QR9 QWK QaAo Qxq Qxl QY QT Qnv Qel QcK QZ Qap QbV Qbu QbQ QhE QTs QFp Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab Q3J Qao QJ Qbv Qag QbA Qj6 QN Qam Qaw.
Import Q6R QUu QahJ Q7p.
Import QLy Qbih Qaa.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Import Qiu Qkb.

Definition YKv:=mark_bind "ca" "alloc".
Definition creation_cut(early second:bool):=
if early then before_mark YKv(creation_prefix second)else creation_prefix second.

Lemma Yili early second:
Yj7(pair_store second 2)(effect_function(YadJ second)5)(creation_cut early second)=true.
Proof. destruct early;[destruct second;vm_compute;reflexivity|apply YePV]. Qed.

Lemma YaNn {F} early second(h en:state 64 F)f args:
reached(creation_cut early second)h(panLang.Call(Some(None,None))f args)en ->
reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en.
Proof.
destruct early;[|auto];unfold creation_cut.
remember(panLang.Call(Some(None,None))f args)as q eqn:E.
intro R.
assert(Images:exists site,reached(creation_prefix second)h site en /\Yckv YKv site q).
{ clear E;induction R as[|a v b t At(site & Path & Rel)Step].
- exists(creation_prefix second);split;[constructor|right;reflexivity].
- destruct(Yeml _ _ _ _ _ _ Rel Step)as(next & Edge & More).
exists next;split;[eapply reached_child;eassumption|exact More]. }
subst q;destruct Images as(site & A & [Eq|Eq]);[now rewrite <-Eq|].
destruct site;cbn[before_mark]in Eq;
try match type of Eq with context[if ?test then _ else _]=>destruct test in Eq end;
try discriminate;rewrite Eq;exact A.
Qed.

Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).



Definition Y1H(root:prog 64)(h:state 64 F)(R:state 64 F->Prop):Prop:=
forall k size f args tail,fills_output k size f args=true ->
(forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->R x ->R z) ->
YdX root h R tail ->YdX root h R(output_pair k size f args tail).

Lemma YaTR(h:state 64 F)early second:
mapped h ->
(forall site f args,(f=strlit "extend_memory" \/second=false /\f=strlit "get_account") ->YJ site f args ->
YcC(creation_cut early second)h Inv site f args) ->
Y1H(creation_cut early second)h Inv ->
YdX(creation_cut early second)h Inv(creation_cut early second).
Proof.
intros M Writers Pair.
enough(Scan:forall n q,Yj7(pair_store second n)(effect_function(YadJ second)5)q=true ->
YdX(creation_cut early second)h Inv q)by exact(Scan _ _(Yili early second)).
intros n;induction n as[|n IH].
all:intros q Check e r y At Ie Run Flow.
all:refine(YdmK o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ _
(fun f=>negb second &&bool_decide(f=strlit "get_account"))_ r Check _(path_mapped _ _ _ _ M At)_ _ Ie Run Flow).
all:try solve[
intros f B;unfold YadJ in B;rewrite !orb_true_iff in B;
destruct B as[[Core|Rd]|[Ex|Wr]];
[left;apply andb_true_iff in Core;exact(proj1 Core)
|right;left;unfold Yacu in Rd;rewrite !orb_true_iff in Rd;
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity
|apply bool_decide_spec in Ex;subst f;left;reflexivity
|now right;right]].
all:try solve[
intros site f args B W Here x p ls rt v z Visit;
refine(Writers site f args _ Here x p ls rt v z(Yn _ _ _ _ _ _ At Visit));
unfold YadJ in B;destruct W as[W|Extra];
[rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;
apply orb_true_iff in B as[R|R];
[unfold Yacu in R;rewrite !orb_true_iff in R;
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W
|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]]
|];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(YbLL _ _ _ Sp Off)as(fuel & k & size & f & args & tail & Bad & _);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(YbLL _ _ _ Sp Off)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
injection E as <-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z(Yn _ _ _ _ _ _ At Visit)).
Qed.
End Prefix.
End Qaxv.

Module QcHp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaJh Q0F QaPZ QaPg Q44 QU Qke Q1S Qbd Qarq Qa0 QUu QaM Qbp QJ QN QbWQ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import alist.
Import extra.

Lemma YfGO(u:S)second ls rt key:
code u=Yi ->Ya u(strlit "ca")key ->
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->
Ya(set_locals ls(dec_clock u))(strlit "contract_address")key.
Proof.
intros C K(vs & A & Look & _).
assert(Args:creation_args second=List.map(fun k=>Var Local(strlit k))["endowment";"ca";"s";"n"])by(destruct second;reflexivity).
rewrite Args in A;cbn[List.map extra.OPT_MMAP eval]in A;rewrite K in A.
destruct(FLOOKUP(locals u)(strlit "endowment"))as[v|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "s"))as[a|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "n"))as[b|]in A;[|discriminate A].
injection A as <-.
unfold lookup_code in Look;rewrite C,YbWT in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma Yh8E(en x z:S)val key:
caller_path account_mark sender_site x Yby en ->
Ya en(strlit "contract_address")key ->
Ya(set_var(strlit "sender")val(set_locals(locals x)z))(strlit "contract_address")key.
Proof.
intros Path K;rewrite YbyT in Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(YcTL _ _ _ _ _ Guard)as ->.
destruct(YS3 _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(YS3 _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & _ & P2).
destruct(Qarq.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
unfold sender_read in P3.
destruct(YS3 _ _ _ _ _ _ _ _ P3 eq_refl)as(m & _ & P4).
destruct(YS3 _ _ _ _ _ _ _ _ P4 eq_refl)as(v & _ & Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
apply Yav;[discriminate|].
change(Ya x(strlit "contract_address")key);rewrite X.
do 2(apply Yav;[discriminate|]).
rewrite creation_set_retdata_shape in Clear.
unfold Ya;rewrite(Yhv _ _ _ _ Clear).
do 2(apply Yav;[discriminate|]);exact K.
Qed.
End QcHp.

Module Qa5y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0F QU Q7G Qiu QUu QaM QQ Qbp Qab QJ QN Qad QQM Qae.
Import Qaxv QaJh QcHp Qke QVK QaPg Qac Qbu.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Definition YS2 second:=match first_mark YKv(creation_body second)with Some p=>p|_=>panLang.Skip end.

Lemma YhSq second:
first_mark(fun p=>YiY p ||YKv p)(creation_body second)=Some(YS2 second) /\
YKv(YBE second)=false /\YKv(YS2 second)=true /\
YS2 second=DecCall(strlit "ca")One(strlit "alloc")[panLang.Const(n2w 24)](Yama(YS2 second)) /\
spine_keeps(strlit "ca")YiY(Yama(YS2 second))=true.
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.

Theorem Yefe(h u:S)second:
mapped h ->caller_path YiY(YBE second)u(creation_body second)h ->
exists x z ca,
caller_path(fun p=>YiY p ||YKv p)(YS2 second)x(creation_body second)h /\Yo x ca /\
memory z=memory x /\Yo z(Yaa ca(n2w 24)) /\
(w2n ca<=w2n Yy ->w2n ca+24<=w2n(Yaa ca(n2w 24))) /\
w2n(Yaa ca(n2w 24))<=w2n Yy /\
caller_path YiY(YBE second)u(Yama(YS2 second))
(set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z)) /\Ya u(strlit "ca")ca /\
reached(creation_body second)h(Yama(YS2 second))
(set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z)).
Proof.
intros M P;destruct(YhSq second)as(First & Different & Marked & Shape & Keep).
destruct(YdlN YiY YKv _ _ _ _ P)as[L|(nd & x & _ & To & Rest)].
{ pose proof(YboG _ _ _ _ _ L)as F;rewrite First in F;injection F as Eq;rewrite Eq in Marked;congruence. }
pose proof(YboG _ _ _ _ _ To)as F;rewrite First in F;injection F as <-.
pose proof(cut_path_reaches _ _ _ _ _ To)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx.
pose proof R as Site;rewrite Shape in Rest,Site.
inversion Rest as[Mk| | |k sh f args q s pc ls rt v z Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(Yae3 x z _ _ _ _ _(proj1 Mx)Enter Ev)as(ca & nb & Hp & Av & -> & Mem & _ & _ & _ & _ & Hn & Room & Lim).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
exists x,z,ca;refine(conj To(conj Hp(conj Mem(conj Hn(conj Room(conj Lim(conj Path _))))))).
split.
2:{ exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Enter Ev S1 eq_refl)). }
unfold Ya;rewrite(YaiX _ _ _ _ _ _ Path Keep);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma Yefd second:
before_mark(fun p=>YiY p ||YKv p)(creation_body second)=creation_cut true second.
Proof. destruct second;reflexivity. Qed.

Theorem YaT9(h u x z:S)second ls rt val:
mapped h ->caller_path YiY(YBE second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->
caller_path account_mark QaJh.sender_site x Yby(set_locals ls(dec_clock u)) ->
exists prior ca,
evaluate(creation_cut true second,h)=(None,prior) /\Yo prior ca /\
(w2n ca<=w2n Yy ->w2n ca+24<=w2n(Yaa ca(n2w 24))) /\
w2n(Yaa ca(n2w 24))<=w2n Yy /\
Ya(set_var(strlit "sender")val(set_locals(locals x)z))(strlit "contract_address")ca.
Proof.
intros M Path Enter Sender.
destruct(Yefe h u second M Path)as(a & b & ca & To & Hp & _ & _ & Room & Limit & _ & LocalKey & _).
destruct(Yz9 _ _ _ _ _ To)as(prior & E & Frame).
rewrite Yefd in E.
exists prior,ca;refine(conj E(conj _(conj Room(conj Limit _)))).
- unfold Yo;rewrite(f_equal globals Frame:globals prior=globals a);exact Hp.
- exact(Yh8E _ _ _ _ _ Sender
(YfGO u second ls rt ca(proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path)))LocalKey Enter)).
Qed.
End Qa5y.

Module Qcay.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QaB QaeS Qbcd Qaqy QeL QFK QY QT Qa2 Qqs Qjf Qb8 QcK QZ Qap QaJ QaF QbV Qak Qbg QCD QWz Qaim Qbr QpV QQ Qer QgR Qqk Qab Qbq Qac Qag Qae0 Qov QN QBl Qk5 Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaXW Q0F QaVk QZi Qke QJ Qaa QatO.

Lemma YeBH(s t:S)ev rec r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) -> Yvh ev rec s t \/YaqI s t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(Ydae _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs s);exact M).
pose proof(YIL ev rec s u Eq St)as A.
assert(Check:Yd9(effect_function YcE 1)YaBm=true)by(vm_compute;reflexivity).
assert(Fl:YaU r)by(destruct Flow as[(v & ->)|(v & ->)];[exact I|reflexivity]).
pose proof(YaxV ev rec Fr Gap _ u last 1 _ Check Mu(proj1(proj1 A))Rej Fl)as B.
exact(YvY ev rec s u t A(YvY ev rec u last t B
(YIL ev rec last t Exit(proj1(proj1 B))))).
Qed.

Lemma YdpN(u en mid t post last:S)ev rec r:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->YaU r ->
YZf u en mid t r ->Yl mid=Yl last ->
Yvh ev rec post last ->Yvh ev rec post t.
Proof.
intros M Fr Gap Flow[(ex & _ & Run & Exit)|(val & w & Run & Tail & Exit)]E A.
- exact(YvY ev rec post last t A(YIL ev rec last t(eq_trans Exit E)(proj1(proj1 A)))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in *.
pose proof(YIL ev rec last v E(proj1(proj1 A)))as B.
assert(Mv:mapped v)by exact(YP _ _ _ _ Run M).
pose proof(YaxV ev rec Fr Gap _ v w 1 _ started_tail_checked Mv(proj1(proj1 B))Tail Flow)as C.
exact(YvY ev rec post last t A(YvY ev rec last v t B
(YvY ev rec v w t C(YIL ev rec w t Exit(proj1(proj1 C)))))).
Qed.
End Qcay.

Module Qbdw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qd6 Qbe Qh1 Qaa3 QDj QaDU QPb QKJ Qaqy QaHz QR9 QWK QaAo Qxq Qxl QY QT Qnv Qel QcK QZ Qap QbV Qbu QbQ QhE QTs QFp Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab Q3J Qao QJ Qbv Qag QbA Qj6 QN Qam Qaw.
Import Q6R QUu QahJ Q7p.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Import QLy.


Import Qbih Qaxv Qae Qaa Qbg Qad QU.

Section Output.
Context {F:Type}(root:prog 64)(h:state 64 F)(R:state 64 F->Prop).

Definition YjYo:Prop:=
forall k size f args x hp en b ls rt val z,
fills_output k size f args=true ->
reached root h(panLang.Call(Some(None,None))f args)en ->
R x ->Yo x hp ->w2n(Yaa hp size)<=w2n Yy ->
(w2n hp<=w2n Yy ->w2n hp+w2n size<=w2n(Yaa hp size)) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(Yaa hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->Ya en k hp ->
QJ.entry_call en f args b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->R z.

Lemma output_quiet k size f args:fills_output k size f args=true ->Yeu f=true.
Proof.
unfold fills_output;intro A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end;
apply andb_true_iff in A as[_ A];apply bool_decide_spec in A;subst f;vm_compute;reflexivity.
Qed.

Lemma Yasn:mapped h ->YjYo ->Y1H root h R.
Proof.
intros M Step k size f args tail Fill Same Tail x r t At Live E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold output_pair in E,At;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock x=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call x(strlit "alloc")[panLang.Const size]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
2:{ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yjh(b,set_locals ls(dec_clock x))(proj1 Mx)
(Yrw x _ _ b ls rt(proj1 Mx)Enter ltac:(vm_compute;reflexivity))_ _ B ex eq_refl). }
destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(Sh & Ret);apply bool_decide_spec in Sh,Ret.
set(en:=set_var k v(set_locals(locals x)u))in *.
set(call:=panLang.Call(Some(None,None))f args)in *.
assert(Site:reached root h(Seq call tail)en)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
destruct(evaluate(Seq call tail,en))as[o last]eqn:Run in E;injection E as <- <-.
match goal with |-R ?out=>refine(Same last out eq_refl eq_refl eq_refl _)end.
injection A as <-.
assert(Fd:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st u size v(proj1 Mx)eq_refl B)as(hp & Ptr & Room & Limit & -> & Mem & G)end.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Byte & _).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M Site).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(call,en))as[out mid]eqn:Write in Run.
assert(AtC:reached root h call en)by(eapply reached_child;[exact Site|constructor]).
assert(Post:out=None /\R mid).
{ assert(Good:YaU out)by(destruct out;[injection Run as <- <-;exact Flow|exact Logic.I]).
unfold call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|injection Write as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|injection Write as <- <-;contradiction].
destruct(clock en=?0)eqn:Clk in Write;[injection Write as <- <-;contradiction|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:QJ.entry_call en f args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try solve[injection Write as <- <-;contradiction].
- destruct(negb _)in Write;[injection Write as <- <-;contradiction|].
injection Write as <- <-;split;[reflexivity|].
match goal with |-R ?w=>refine(Same z w eq_refl eq_refl eq_refl _)end.
refine(Step k size f args x hp en p l sh val z Fill AtC Live Ptr Limit Room Mem G D Byte _ Ent Body).
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- injection Write as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yjh(p,set_locals l(dec_clock en))(proj1 Men)
(Yrw en _ args p l sh(proj1 Men)Ent(output_quiet _ _ _ _ Fill))_ _ Body ex eq_refl). }
destruct Post as(-> & I).
exact(Tail mid _ last(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Write))I Run Flow).
Qed.
End Output.
End Qbdw.

Module QbjO.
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
Import QaA Qavd Qbt5 QGm QY QzN QKl Qqa Qp7 QoU QaxW Qf7 QaD Qj8 QdL Qbf QaG QN Qaq Qar.
Import QaBF QDj QSD Qaf6 Qkh QKJ Qb9 QaAU QcH QjB Quw Qas Qap QaV QaE Qan Qad QFC Qb8 QsG QhE Qk5 QbQ Qaw Qnq QQd QaVX QaO QaT Qeu Qng Qbm Qa9 Qkl QaeS Qae Qcf QZ QbA.
Import alist.
Import extra.
Import QPl Qbih Qbdw QT Qy3 Qmt Qla QhF Qbc QJ QU QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.


Definition writer_cells {F}(en z:state 64 F)(hp:word 64):Prop:=
globals z=globals en /\
(forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory en a) /\
(forall a,scratchStart<=w2n a ->memory z a=memory en a).

Lemma YaSR {F}(x en z:state 64 F)hp size body ret:
Yo x hp ->w2n(Yaa hp size)<=w2n Yy ->
w2n hp+w2n size<=w2n(Yaa hp size) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(Yaa hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->
evaluate(body,en)=(Some(panSem.Return ret),z) ->writer_cells en z hp ->
fresh_output x z hp(Yaa hp size).
Proof.
intros P Max Room Mem Gl D B Run(G & Low & High).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
constructor.
- exact P.
- unfold Yo;rewrite G,Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yaa;apply aligned_align.
- lia.
- intros k Ne;rewrite G,Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(eq_trans Dz D).
- exact(eq_trans Bz B).
- intros a A End;rewrite(Low a A End),Mem;reflexivity.
- intros a A;rewrite(High a A),Mem;reflexivity.
Qed.

Lemma YaRu {F}(en z:state 64 F)hp ret:
code en=Yi ->Ya en(strlit "out")hp ->w2n hp+32<=scratchStart ->
evaluate(Yh guestFn_u256_to_be32,en)=(Some(panSem.Return ret),z) ->
writer_cells en z hp.
Proof.
intros C Key Room Run.
destruct(YaSo en z hp ret C Key ltac:(change(dimword 64)with 18446744073709551616;
change scratchStart with 2952790016 in Room;lia)Run)as(G & W).
split;[exact G|split;intros;apply W;lia].
Qed.

Definition output_callee(f:mlstring) (size:word 64)(b:prog 64):Prop:=
(size=n2w 32 /\f=strlit "u256_to_be32" /\b=Yh guestFn_u256_to_be32) \/
(size=n2w 24 /\
((f=strlit "compute_contract_address" /\b=Yh guestFn_compute_contract_address) \/
(f=strlit "compute_create2_contract_address" /\b=Yh guestFn_compute_create2_contract_address))).

Lemma YaLU {F}(en:state 64 F)k size f args hp b ls rt:
code en=Yi ->fills_output k size f args=true ->Ya en k hp ->
QJ.entry_call en f args b ls rt ->
output_callee f size b /\Ya(set_locals ls(dec_clock en))(strlit "out")hp.
Proof.
intros C A Key(vs & Eval & Look & _).
assert(F1:FLOOKUP Yi(strlit "compute_contract_address")=Some(
[(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],(Yh guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
assert(F2:FLOOKUP Yi(strlit "compute_create2_contract_address")=Some(
[(strlit "addr",One);(strlit "salt",One);(strlit "code",One);(strlit "n",One);(strlit "out",One)],
(Yh guestFn_compute_create2_contract_address,One)))by(vm_compute;reflexivity).
unfold fills_output in A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end.
all:apply andb_true_iff in A as[A Name];apply andb_true_iff in A as[Dst Size];
apply bool_decide_spec in Dst,Size,Name;subst f size;rewrite <-Dst in Eval;
cbn[extra.OPT_MMAP]in Eval;unfold Ya in Key;
change(eval en(Var Local k))with(FLOOKUP(locals en)k)in Eval;rewrite Key in Eval;
repeat match type of Eval with context[eval ?st ?q]=>destruct(eval st q);try discriminate Eval end;
cbn in Eval;try discriminate Eval;injection Eval as <-;
unfold lookup_code in Look;rewrite C in Look;first[rewrite Yhlj in Look|rewrite F1 in Look|rewrite F2 in Look];
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;
[unfold output_callee;auto 8|unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
End QbjO.

Module Q7M.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QauI Qxq QanJ QT Qpd QXl Qax Qap Qbu Qgx QQ QjR QWx QEI Qamd Qab ReachKey Qao QJ QN Qy8 Qact.
Import QbV QU Qae QyJ QZ.
Import extra.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.

Definition alive_call(q:prog 64):bool:=match q with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "is_account_alive")
|_=>false end.
Definition Yhz6:=Eval vm_compute in grow_bad alive_call[]20.
Definition YVs f:=negb(Ydv Yhz6 f).
Definition Yfgr op q:=alive_call q && match q with
|panLang.DecCall _ _ _[Var Local name]_=>negb(bool_decide(name=Ygx op))
|_=>true end.

Example alive_closed:forallb(YaE alive_call YVs)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example funds_alive_scan op:(op=241 \/op=242) ->
donly alive_call YVs 8(Yey op)=true /\
rrk_check alive_call YVs(fun _=>true)(fun _=>true)(Ygx op)(YJN op)=true /\
forallb(YaE(Yfgr op)YVs)(functions guestAst)=true /\
excludes_site(Yfgr op)YVs(Yey op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma YVW {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->YG ev ->
YfD e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(Yey op)e site x ->YJ site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Enter.
destruct(YaVF op Op)as(Cut & _ & Scan & _).
destruct(funds_alive_scan op Op)as(Only & Check & Closed & No).
assert(Mk:alive_call site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(Yaqs alive_call YVs(Ygx op)alive_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(YbO0 alive_call YVs(fun _=>true)(fun _=>true)(Ygx op)(YJN op)z
(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold Yaw4;intros;exact I)alive_closed(YJN op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)No At)as E.
unfold Yfgr in E;rewrite Mk in E.
assert(Args:args=[Var Local(Ygx op)]).
{ destruct site;try discriminate E;destruct Here as(_ & <-).
repeat match type of E with context[match ?u with _=>_ end]=>destruct u;try discriminate E end.
cbn[andb]in E;apply Bool.negb_false_iff in E;apply bool_decide_spec in E;now subst. }
subst args;destruct Enter as(vs & Av & Look & _).
cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
End Q7M.

Module QbGM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qbe Qkh QDj QWp QarQ QKJ Qvg Qas QY QT QU Qan QZ Qap Qap0 Qaj QaD Qhk QQ Qa6 Qab Qai QJ QaW Qag Qaa QN QkW QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.
Theorem Ydxy input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->YdQ en bs tx target ->
C en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\Yj z ev 32=Yj en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga)Run.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(YfL en bs tx target Read Mode)as(Kp & Kb).
destruct(Y4R input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T(proj1 Cell)RM Sponge target Kp Kb Addr)as(R & High).
split.
2:{ unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yj;apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem YjSN input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->YdQ en bs tx target ->
C en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\Yj z ev 32=Yj en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga)Run.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(YfL en bs tx target Read Mode)as(Kp & Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YaXu input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
split.
2:{ unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yj;apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem Yfpf input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->record_words en z rec /\Yj z ev 32=Yj en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(YjSN input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl(or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live)B)as(Mid & Len).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ transitivity(Yj y ev 32);[exact(f_equal(fun m=>m(ev+n2w 32)%w)(f_equal fst Data))|exact Len]. }
intros i I;unfold Yj.
transitivity(memory y(rec+n2w i)%w);[exact(f_equal(fun m=>m(rec+n2w i)%w)(f_equal fst Data))|exact(Mid i I)].
Qed.
End QbGM.

Module QcZ9.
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
Import QdV QaB QaBH Qcp Qas QRr Qg6 QKg Qip Qac.
Import Qi7 QbeD QaBn Quw Qeu QT QU Qan Qp7 Qaj QaD QMX QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qaa Qbf QaG QKO QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Import QaJg.
Theorem YjSD input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YaI5 bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YgAd bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms _
s t key ret(reached_root _ _)RM Kp Kb Ka Run).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(Ycu0 bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End QcZ9.

Module QctV.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Qcp QY QT Qah QU Qan Qaj Qlj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import QMX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YguB input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yba start ws ->w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YQ guestAst _ initial D)).
assert(W: YFA(Yh guestFn_get_account_optional)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW(Rm & Ro & Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(YjS input ctxt initial k sys after_block_read en D Sys
(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(QMX.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(YwJ input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia)Hq Aq ltac:(lia)Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yaa4 en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(YaTD ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(Ycho ws(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(Ybvc s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next & N & Grow & _).
unfold Yo in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(Yh4 s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(Ytb s hp item Ready b len Seg);lia.
Qed.
End QctV.

Module QctW.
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
Import QaA Qb9 QT QU Qan Qaj QMX QQ QbZ Qsk Qn5 QTy Qab Qai QJ Qh5 Qaa QKX QaG QaR QKO QN QG Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Theorem YguF input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yb1 s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X RM RX)as Tables.
apply(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: YFA(Yh guestFn_get_account_optional)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW(Rm & Ro & Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yaa4 en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)
as(Post & Own & Keep).
exact Own.
Qed.
End QctW.

Module QduE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QaAl Qkh QaCJ QDj QaBY Qf3 QaJg Qaf6 QWp Qbrr Qvg Qas QY QT QU Qan QZ Qap QTN Qaj QaD Qhk QQ Qa6 Qab Qai QJ QaW Qaa QN QkW QG Qet Qad.
Import Qbn QaA Qjc Qbm QbW Qaf3 Qar QaT Qbb QaO QaI Qa9 Qcd.
Import QcZ9 QctV QcHl QctW Qbdq Qap0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem Yj3X input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->YdQ en bs tx target ->
C en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode
(((Reg & Cell) & ((Rows & Cache) & aa & ak & Linked) & (Ix & Ord & Links) & Saved) & Bf & Ga)Run.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(YfL en bs tx target Read Mode)as(Kp & Kb).
destruct(YguC input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Mode Fr Linked Sp ltac:(lia)Run)as(Iz & Lz).
assert(R:YeG en z bs tx msg fence first).
{ intros owns Own;exists owns;split;[|auto].
exact(YguF input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM owns Own). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YaXu input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
destruct(proj2(YjSD input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W & Rest).
pose proof(YgAa en z _(proj1 M)Run)as Keys.
pose proof(YgAc en z sp ret M Sp Run)as Sz.
split.
- split.
+ split;[exact(YpL o en z _ _ _ _ _ Reg R)|].
refine(YaoA en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+ split.
2:{ refine(conj(conj Iz Rest)(YpA o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa,ak;exact Lz];split.
* intros L I;exact(YaIP input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
* intros ws item key I.
destruct Layout as(w & row & L & Work & _ & _ & _ & Original & _).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(YguB input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+ refine(Yio en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yj;apply High;pose proof Fr as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold Ymm in Off.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Ga as(hp & fp & top & (H & Fp & St) & Base & Hi & L & Le & Up & _ & Af & As).
rewrite Sp in St;injection St as <-.
destruct(proj1(proj1 Iz))as(stop & _ & _ & _ & Hz & Al & Lim & _).
destruct(YgAb en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)
as(next & Ptr & Grow & _).
unfold Yo in Hz;rewrite Hz in Ptr;injection Ptr as <-.
exists stop,fp,sp;split.
* split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
* exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End QduE.

Module QbJ8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QaAl Qkh QaCJ QDj QaBY Qf3 QaJg Qaf6 QWp Qbrr Qvg Qas QY QT QU Qan QZ Qap QTN Qaj QaD Qhk QQ Qa6 Qab Qai QJ QaW Qaa QN QkW QG Qet Qad.
Import Qbn QaA Qjc Qbm QbW Qaf3 Qar QaT Qbb QaO QaI Qa9 Qcd.
Import QcZ9 QctV QcHl QctW Qbdq Qap0.
Import Qae QduE Qbe Qag QarQ Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.
Theorem Yc04 input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Yj3X input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl(or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live)B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(Move y);assumption.
Qed.
End QbJ8.

Module Qcaz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QDj QbGM QbJ8 QJ3 Qaf6 QWp QarQ QSD QKJ Qbua QR9 QUK Qvg Qas Qxq QT QU Qkb Qan QZ Qap Qbu QaE Qgx Qaj Qnl QaD Qhk QhE Qkl QQ Qa6 Qab Qai Qao QJ Qac Qaa QN QG Qam Qaw Qae.
Import QY.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem Yj2a input ctxt s0 k sys h op ev rec a lower kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YD h ev ->Yl h=Yl s ->
Y7 s ->Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Yxz s ev msg bs ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
YJ site f args ->reached(before_mark YbU(Yh f0))h site x ->Live ev rec a x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z /\record_words x z rec /\Yj z ev 32=Yj x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\YcL bs addr).
{ refine(Yg36 op h x ev bs site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter _).
exact(YcWI s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX))))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:YdQ en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(Yasl input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(Ydxy input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YVW op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+ exact(Yc04 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(Yfpf input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qcaz.

Module Qalb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QH1 QT Qax QbV Qbi Qbz Q7D Qan0 QJ QkZ Qaa QN Qy8 QKi Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Section Route.
Variables(target leaf:prog 64->bool) (allow:funname->bool).
Fixpoint route_to(p:prog 64):option(prog 64):=
if target p then Some p else if leaf p then None else
match p with
|Seq a b=>if excludes_site leaf allow a then route_to b else None
|Dec _ _ _ b=>route_to b
|DecCall _ _ f _ b=>if allow f then route_to b else None
|_=>None end.
Hypothesis closed:forallb(YaE leaf allow)(functions guestAst)=true.
Lemma Yahy {F} p node:route_to p=Some node ->forall(s t:state 64 F)goal,
code s=Yi ->reached p s goal t ->leaf goal=true ->
exists x,reached p s node x /\reached node x goal t.
Proof.
induction p;intros Scan st last goal C Reach Mark;cbn[route_to]in Scan;
destruct(target _)eqn:Test in Scan;try solve[injection Scan as <-;exists st;split;[constructor|exact Reach]].
all: repeat match type of Scan with context[if ?b then _ else _]=>destruct b eqn:? in Scan end;try discriminate Scan.
all: destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try congruence;
pose proof(Ye5 _ _ _ _ C Edge)as Cu;
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as Here.
- inversion Edge;subst.
destruct(IHp Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(Yn _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+ match goal with H:excludes_site leaf allow _=true|-_=>pose proof(YaT leaf allow closed _ _ _ _ Cu H Tail);congruence end.
+ destruct(IHp2 Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(Yn _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _,H:allow _=true|-_=>pose proof(Yeh leaf allow closed _ _ _ _ _ _ C E H)as No end.
pose proof(YaT leaf allow closed _ _ _ _ Cu No Tail);congruence.
+ destruct(IHp Scan _ _ _ Cu Tail Mark)as(x & A & B);exists x;split;[exact(Yn _ _ _ _ _ _ Here A)|exact B].
Qed.
End Route.

Definition price_leaf(q:prog 64):bool:=
wmark(strlit "code_address")q || match q with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")
|_=>false end.
Definition Ykfu:=Eval vm_compute in grow_bad price_leaf[]20.
Definition YZ3 f:=negb(Ydv Ykfu f).
Example price_leaf_closed:forallb(YaE price_leaf YZ3)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition YcGU op:=price_and_warm(Ygx op)(Yagz op).
Example price_route op:(op=244 \/op=250) ->
route_to price_site price_leaf YZ3(YdN(Yh(Yi7 op)))=Some(YcGU op).
Proof. intros[->| ->];reflexivity. Qed.
End Qalb.

Module QayT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanJ QT QU Qax Qap QbV QCX Qbi QQ QjR QQy Qgf QWx Qamd Qan0 Qrq ReachKey QavP QJ QkZ Qaa QN Qy8 QKi Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaE m ax)(functions guestAst)=true.
 
Lemma YgGk {F} ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:
YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
forall p cut(s u:state 64 F)q bound,
nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->
YlM s ev rec root bs pl rows n0 bo arr tx log builder msg fence first ->
(bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->
exists z,reached p s cut z /\reached cut z q u /\mapped z /\
YlM z ev rec root bs pl rows n0 bo arr tx log builder msg fence first /\
(scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as <-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
cbn[scanned_to];exact Prev.
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(a & en & Edge & More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(Yrh _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yi)by exact C.
pose proof(YaT m ax closed _ _ _ _ Ce Off More);congruence.
+ lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>
lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>
assert(Bind:Yw5 s(set_var k val(set_locals(locals s)z0))k f args)
by(destruct E as(vs & A & L & _);exists vs,b,ls,rt,val,z0;auto);
pose proof(YP _ _ _ _ B M)as Mu;
pose proof(YeXe s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place(proj1 Ps)Bind)as Pm;
pose proof(YYa s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe(proj1(proj1(proj2(proj2(proj1 Ps)))))Bind(proj2 Ps))as Im;
pose proof(proj1 Ps)as(_ & _ & Stack & _);
pose proof(Ya2o key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;
destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YbAf key bound k f)Cut Dn Mu(conj Pm Im)Km More Mark)as(z & Path & Last & Mz & Pz & Kz);
exists z;split;[exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];
cbn[scanned_to];rewrite Price;exact Kz
end end.
Qed.
End PriceReach.

Import ListNotations.
Definition YhFN:=Eval vm_compute in grow_bad price_site[]20.
Definition outside_price f:=negb(Ydv YhFN f).
Example closed_price:forallb(YaE price_site outside_price)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example price_scan op:(op=244 \/op=250) ->
donly price_site outside_price 7(YdN(Yh(Yi7 op)))=true /\
rrk_check price_site Ybwi(wlf op)wal(Ygx op)(Yn0 op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem Yby0 {F} op(e x:state 64 F)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped e ->YG ev ->
let J:=fun u=>YlM u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(YdN(Yh(Yi7 op)))e goal x ->price_site goal=true ->
J x /\Ya x(Ygx op)(ev+n2w 240)%w.
Proof.
intros Op M Fr J Entry At Mk.
destruct(price_scan op Op)as(Scan & Check).
destruct(YgGk price_site outside_price(Ygx op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr(or_introl eq_refl)
_ _ e x goal false(cut_setup op Op)Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz(cut_scanned op Op)).
split.
- exact(Yktj op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz Kz Rs Mk).
- exact(proj2(YbO0 price_site Ybwi(wlf op)wal(Ygx op)(Yn0 op)z
(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold Yaw4;intros;exact I)price_spine_checked(Yn0 op)Check
z goal x(proj1 Mz)(reached_root _ _)I Kz Rs Mk)).
Qed.
End QayT.

Module Qatm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YbbI(q:prog 64):bool:=
match q with
|DecCall _ _ f _ b=>YZ3 f &&excludes_site price_leaf YZ3 b
|panLang.Call(Some(_,None))f _=>YZ3 f
|_=>false end.

Lemma Yako q(s x:S)site:
YbbI q=true ->mapped s ->reached q s site x ->price_leaf site=true ->
site=q /\x=s.
Proof.
intros Scan M At Mark.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Edge & Tail)];[auto|].
pose proof(proj1 M)as C;pose proof(Ye5 _ _ _ _ C Edge)as Cu.
assert(No:excludes_site price_leaf YZ3 a=true).
{ destruct Edge;try discriminate Scan.
- destruct kind as[[d[hand|]]|];try discriminate Scan.
exact(Yeh _ _ price_leaf_closed _ _ _ _ _ _ C H Scan).
- apply andb_true_iff in Scan as[A B].
exact(Yeh _ _ price_leaf_closed _ _ _ _ _ _ C H A).
- apply andb_true_iff in Scan;exact(proj2 Scan). }
pose proof(YaT _ _ price_leaf_closed _ _ _ _ Cu No Tail);congruence.
Qed.

Lemma YauH op:(op=244 \/op=250) ->
YbbI Yiu=true /\YbbI(Yagz op)=true /\
YbbI delegated_warm=true /\excludes_site price_leaf YZ3 delegation_charge=true.
Proof. intros[->| ->];vm_compute;auto. Qed.

Lemma charge_site(s x:S)site:
mapped s ->reached(Seq delegation_charge delegated_warm)s site x ->price_leaf site=true ->
site=delegated_warm /\evaluate(delegation_charge,s)=(None,x).
Proof.
intros M At Mark.
destruct(YauH 244(or_introl eq_refl))as(_ & _ & Check & No).
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(a & u & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ price_leaf_closed _ _ _ _(proj1 M)No Tail);congruence.
- assert(Mu:mapped u)by(eapply YP;[eassumption|exact M]);destruct(Yako _ _ _ _ Check Mu Tail Mark)as(-> & ->);auto.
Qed.

Section Exclusion.
Context(ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation J:=(fun x:S=>YlM x ev rec ev bs pl rows n bo arr tx log builder msg fence first).

Definition Yb3U site(x:S):Prop:=
exists f args p ls rt,YJ site f args /\QJ.entry_call x f args p ls rt /\
(f=strlit "warm_address" ->~YEg(set_locals ls(dec_clock x))ev) /\
(f=strlit "ext_code_of" ->
let en:=set_locals ls(dec_clock x)in
Yee en bs pl rows n bo arr tx log builder msg fence first ->
~exists target,Ya en(strlit "addr")target /\YdQ en bs tx target).

Lemma YglI(x:S)k sh name tail key:
mapped x ->Yee x bs pl rows n bo arr tx log builder msg fence first ->
Ya x name key ->YdQ x bs tx key ->
~Yb3U(DecCall k sh(strlit "ext_code_of")[Var Local name]tail)x.
Proof.
intros M Handles Word Key(f & args & p & ls & rt & (<- & <-) & (vs & Args & Look & _) & _ & Bad).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
apply(Bad eq_refl).
- match goal with |-Yee ?st _ _ _ _ _ _ _ _ _ _ _ _=>exact(conj(Yh2 x st _ _ _ _ _ _ _ _ _ _ _ _(proj1 Handles)eq_refl eq_refl eq_refl)(proj2 Handles))end.
- exists key;split;[reflexivity|eapply YCQ;[exact Key|reflexivity|reflexivity|reflexivity]].
Qed.

Lemma YiVh(g x:S)val site:
mapped g ->YG ev ->J g ->Yabg g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->
reached YRL g site x ->price_leaf site=true ->~Yb3U site x.
Proof.
intros M Fr(Live & _)Priced Dl Project At Mark.
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold YRL in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>
cbn[eval]in Eq;rewrite Dl in Eq;
destruct Priced as[(other & ->)|(key & fee & R & Rel)];
[injection Eq as <-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as <-]
end.
- change(reached panLang.Skip g site x)in Tail.
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(? & ? & Impossible & _)];[discriminate Mark|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g site x)in Tail.
destruct(charge_site g x site M Tail Mark)as(-> & Run).
destruct(YbXt g x ev rec ev bs pl rows n bo arr tx log builder msg fence first key M Fr Fr(or_introl eq_refl)Live Rel Run)as(_ & K & Loc).
intros(f & args & p & ls & rt & (<- & <-) & Enter & Bad & _).
apply(Bad eq_refl);exists key;split;[|exact K].
exact(Y4K x(strlit "code_address")key p ls rt(YP _ _ _ _ Run M)ltac:(unfold Ya;rewrite Loc;exact Word)Enter).
Qed.

Lemma Yhzu tail(g x:S)val site:
(YbbI tail=true /\exists rest,tail=YapV rest) ->mapped g ->YG ev ->J g ->
Yabg g ev val ->YasA g bs tx val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->
reached(Seq YRL tail)g site x ->price_leaf site=true ->~Yb3U site x.
Proof.
intros Op M Fr Entry Placed Pr Dl Project At Mark.
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- exact(YiVh u x val site M Fr Entry Placed Dl(Project 1)Tail Mark).
- match goal with Run:evaluate(YRL,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YP _ _ _ _ Gate M)as Mu.
destruct(Yako _ _ _ _(proj1 Op)Mu Tail Mark)as(-> & ->).
destruct Entry as(Live & Ix & Handles).
destruct(Yb6V g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)Live Ix Pr Placed Dl(Project 1)Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
pose proof(YeS3 g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)Live Handles Placed Dl(Project 1)Gate)as Hu.
destruct(proj2 Op)as(rest & ->);unfold YapV.
refine(YglI u _ _ _ _ key Mu(conj Iu Hu)_ Ku).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.

Lemma Yhzt tail(mid x:S)val site:
(YbbI tail=true /\exists rest,tail=YapV rest) ->mapped mid ->YG ev ->J mid ->
Yabg mid ev val ->YasA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price tail)mid site x ->price_leaf site=true ->~Yb3U site x.
Proof.
intros Op M Fr Entry Placed Pr Dl At Mark.
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
refine(Yhzu tail g x val site Op M Fr(Ypj mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Entry)
(YTC mid g ev val eq_refl Placed)(YaJt mid g _ _ _ Pr eq_refl eq_refl eq_refl)_ _ Tail Mark).
- exact Dl.
- intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply YaS.
Qed.
End Exclusion.
End Qatm.

Module Qa5z.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QH1 QT Qax QbV Qbi Qbz Q7D Qan0 QJ QkZ Qaa QN Qy8 QKi Qact.
Import QyJ Qalb QayT Qatm QCS QWx Qadi Qbu Q71 QjR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.

Definition paid_tail op:=after_warm_tail(YJN op).
Definition YaCU op:=price_and_warm(Ygx op)(paid_tail op).

Lemma Yaa7 op:(op=241 \/op=242) ->
route_to price_site price_leaf YZ3(Yey op)=Some(YaCU op) /\
YbbI(paid_tail op)=true /\
(exists rest,paid_tail op=YapV rest).
Proof. intros[->| ->];split;[reflexivity|split;[vm_compute;reflexivity|eexists;reflexivity]|reflexivity|split;[vm_compute;reflexivity|eexists;reflexivity]]. Qed.

Definition YcuT op:=before_mark price_site(YJN op).

Lemma YdKX op:(op=241 \/op=242) ->
checked_binding_spine price_site outside_price(YJN op)=true /\
fallthrough_check(YaMr op)YbCQ(YcuT op)=true /\
keeps_operand_on_descent(Ygx op)(YaMr op)(YcuT op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
End Qa5z.

Module Qa25.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanJ QT QU Qax Qap QbV QCX Qbi QQ QjR QQy Qgf QWx Qamd Qan0 Qrq ReachKey QavP QJ QkZ Qaa QN Qy8 QKi Qact.
Import Qa5z QyJ QayT Qci Qadi Qb25 Qbe QH1 QCS Qao Qac Qag QNI Qaf Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Theorem Yj2p {F} op(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let J:=fun x=>YlM x ev rec root bs pl rows n bo arr tx log builder msg fence first in
J s ->Ya s(Ygx op)(ev+n2w 240)%w ->evaluate(YcuT op,s)=(None,t) ->J t.
Proof.
intros Op M Fr Root Geo J Js Word Run.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->J x ->J y).
{ intros x y E;apply(Ypj x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
destruct(YdKX op Op)as(_ & Checked & Keeps).
refine(YctQ(YcuT op)s J(Ygx op)(ev+n2w 240)%w Same(YaMr op)YbCQ _ _ _ Checked Keeps s t(reached_root _ _)Js Word Run).
- intros q Q x y At Px Key E;apply orb_true_iff in Q as[Read|Warm].
+ pose proof(Ydf _(YbP 5)q Read x y None(YN _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(Ypj x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+ assert(Orig:q=YaCG(Ygx op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;exact(Yc0a x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E).
- intros site f args Q Here x body ls rt rv y At Px Key Enter E.
unfold YbCQ in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+ destruct Enter as(vs & _ & Look & _);pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbP 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(Ypj x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+ apply bool_decide_spec in Charge;eapply YbHp;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+ apply bool_decide_spec in Cost;eapply YbHp;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem Ykta {F} op(s x:state 64 F)goal ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
YlM s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(Ygx op)(ev+n2w 240)%w ->
reached(YJN op)s goal x ->price_site goal=true ->YlM x ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _(proj1(YdKX op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfW _ _ _ _ _ Path)as(t & Run & Mem).
pose proof(Yj2p op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(Ypj t x ev rec root bs pl rows n bo arr tx log builder msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QNI.reached_byte_order _ _ _ _ At)|exact Jt].
Qed.

Lemma YgAm op:(op=241 \/op=242) ->
donly price_site outside_price 8(Yey op)=true /\
rrk_check price_site outside_price(fun _=>true)(fun _=>true)(Ygx op)(YJN op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem Yaxf {F} op(e x:state 64 F)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->YG ev ->
let J:=fun u=>YlM u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(Yey op)e goal x ->price_site goal=true ->
J x /\Ya x(Ygx op)(ev+n2w 240)%w.
Proof.
intros Op M Fr J Entry At Mk.
destruct(YaVF op Op)as(Cut & _ & Sc & _).
destruct(YgAm op Op)as(Scan & Check).
destruct(YgGk price_site outside_price(Ygx op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)
_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz Sc).
split.
- exact(Ykta op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz Kz Rs Mk).
- exact(proj2(YbO0 price_site outside_price(fun _=>true)(fun _=>true) (Ygx op)(YJN op)z
(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold Yaw4;intros;exact I)closed_price(YJN op)Check
z goal x(proj1 Mz)(reached_root _ _)I Kz Rs Mk)).
Qed.
End Qa25.

Module QbpA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QcZN QblF QUK Qvg Qas QT QU Qkb QXl Qel Qan QaK Qap QaE Qgx Qaj QaD Qhk QhE QQ Qa6 Qgf Qab Qai Qao QJ Qac QkZ Qaa QN QG Qaz Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation C:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yg5X(start d:S)op:Prop:=
exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
Yh(Yaz op)=Yh f0 /\
reached QG.entry_call start(Yh f0)h /\reached Yz d(Yh f0)h /\
Yl h=Yl s /\
YD s ev /\YG ev /\w2n rec+104<=w2n ev /\
Yel ev rec a /\Yen ev rec a /\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of") /\YJ site f args /\
reached(YdN(Yh f0))h site x /\C ev rec a x /\
QJ.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~YEg(set_locals ls(dec_clock x))ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->
let en:=set_locals ls(dec_clock x)in
Yee en bs pl rows n bo arr tx log builder msg fence first ->
~exists target,Ya en(strlit "addr")target /\YdQ en bs tx target) /\~C ev rec a z.

Lemma YaYW input ctxt s0 k sys d op lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Yah bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yg5V s bs pl rows n bo arr tx log buf address msg fence first lo start d op ->
Yg5X start d op.
Proof.
intros D start main Sys Dispatch U P Time Sponge KeyGap After Order Layout
(f0 & h & ev & rec & a & site & f & args & x & p & ls & rt & val & z &
Kind & Fn & Hit & LocalHit & E & Ev & Fr & Gap & Clear & Hand & Cell & Names & Here & At & Live & Enter & Run & Cold & Site & Lost).
exists f0,h,ev,rec,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
intros -> en Idx(target & Addr & Mode);apply Lost.
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Handler.
destruct(YgN Yhe _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
exact(proj1(YglL input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Sponge KeyGap After Fr Gap Clear Layout Order Addr Mode
(Yc9n s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl Live)Idx Run)).
Qed.
End Loss.
End QbpA.

Module QduF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qpd QU QGP QcsF Qan Qap QCX Qaj Qhk QasS QKZ QQ Qa6 Qab Qai Q1s QJ QaS Qaa QN QbJO QG Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import ListNotations.
Theorem YkgP input ctxt s0 k sys en z lower orig val ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yiu en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
let J:=fun u=>YlM u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YG ev ->J en ->Ya en(strlit "addr")orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(Yiu,en)=(Some(panSem.Return val),z) ->
J z /\Yabg z ev val /\YasA z bs tx val.
Proof.
intros D start main Sys RealPrice U Saved Time Floor Order J Fr(Live & Ix & Handles)Aen High Fit Call.
pose proof(reached_root main sys)as Active.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Mstart(Yn _ _ _ _ _ _ Sys RealPrice))as Ms.
set(P:=fun u:state 64 HostMemory.HostMemory=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first).
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z /\ordered_message_handles z bs msg /\YaG(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws & Arg & Look & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=Yi),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(Yb7I input ctxt s0 k sys sys(set_locals l(dec_clock en))y orig v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry])U Saved Time Floor(Yh2 en(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Arg0(or_introl(conj High Fit))Fr Fr(N.le_refl _) (Ynw en(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)Handles E)as(Py & Hy & By).
split;[exact Py|split;[exact Hy|]].
destruct Py as(_ & _ & _ & _ & a & b & (h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(Yenh en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(PriceEntry pc l sh v y Entry E))).
pose proof(YaUD en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Pz.
pose proof(Ya3E en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Placed.
destruct(YeAS input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active RealPrice)U Saved Time Floor(Yh2 en en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Aen High Fit Call)as(Iz & Pr).
exact(conj(conj Pz(conj Iz Hz))(conj Placed Pr)).
Qed.
End QduF.

Module Qbgj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbpA QayT Qalb Qatm QduF QUK Qas QT QU Qkb QGP Qan QaK QZ Qap QCX QaE Qaj Qbi Qpb QKZ QQ Qa6 Qab Qai Q1s Q7D Qan0 Qao QJ Qag QkZ Qaa QN QG Qy8 Qam QKi Qaw Qae.
Import QH1 Qbu Q71.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import ListNotations.

Lemma YdNq input ctxt s0 k sys h s x f0 mark name tail site lower ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(YbbI tail=true /\exists rest,tail=YapV rest) ->mapped h ->YG ev ->
let J:=fun u:state 64 HostMemory.HostMemory=>YlM u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J s ->Ya s name(ev+n2w 240)%w ->
reached(before_mark mark(Yh f0))h(price_and_warm name tail)s ->
reached(price_and_warm name tail)s site x ->price_leaf site=true ->
~Yb3U ev bs pl rows n bo arr tx log builder msg fence first site x.
Proof.
intros D start main Sys Handler U P Time Floor Order Op Mh Fr J Js Orig Price At Mark.
pose proof(path_mapped _ _ _ _ Mh Price)as M.
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n Yy<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Look)as ->;
set(en:=set_locals ls(dec_clock s))in *;
assert(Aen:Ya en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 M),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look];reflexivity);
assert(Je:J en)by exact(Ypj s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Js).
- destruct(Yako _ _ _ _(proj1(YauH 244(or_introl eq_refl))) (M:mapped en)Tail Mark)as(-> & ->).
exact(YglI ev bs pl rows n bo arr tx log builder msg fence first en(strlit "code")(Comb[One;One])(strlit "addr")YaUd orig M(proj2 Je)Aen(or_introl Range)).
- assert(Real:reached main sys Yiu en).
{ destruct(YgN mark _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local name]Handler Price(conj eq_refl eq_refl))as(a & R & Here).
eapply reached_child;[exact R|];destruct a;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
match goal with R:evaluate(Yiu,en)=(Some(panSem.Return _),_)|-_=>rename R into Run end.
destruct(YkgP input ctxt s0 k sys en _ lower orig _ ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Real U P Time Floor Order Fr Je Aen(proj1 Range)(proj2 Range)Run)as(Jz & Placed & Pr).
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end.
match type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
refine(Yhzt ev rec bs pl rows n bo arr tx log builder msg fence first tail mid x rv site Op(YP _ _ _ _ Run M)Fr
(Ypj z mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Jz)
(YTC z mid ev rv eq_refl Placed)(YaJt z mid _ _ _ Pr eq_refl eq_refl eq_refl)_ Tail Mark)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YaWU input ctxt s0 k sys s d op lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys Yz d ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Y7 s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
~Yg5X s bs pl rows n bo arr tx log buf address msg fence first lo start d op.
Proof.
intros D start main builder Sys Dispatch U P Time Floor Order Arena
(Ix & (child & r & aa & ak & _ & _ & _ & (E' & _) & Linked) & _)
(f0 & h & ev & rec & a & site & f & args & x & p & ls & rt & val & z &
Kind & Fn & Hit & LocalHit & E & Ev & Fr & Gap & Clear & Hand & Cell & Names & Here & At & Live & Enter & Run & Cold & Site & Bad & Lost).
unfold YD in E',Ev;rewrite Ev in E';injection E' as <-.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yi7 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & <-).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Mark:price_leaf site=true).
{ destruct Names as[W| ->].
- rewrite(proj1(Site W));reflexivity.
- unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(price_route opcode Op)
h x site(proj1 Mh)At Mark)as(mid & Price & Tail).
assert(Entry:YlM h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)
(conj(YIR bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
(proj1 Cell)(ex_intro _ aa(ex_intro _ ak Linked)))Ix)). }
destruct(Yby0 opcode h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(YdNq input ctxt s0 k sys h mid x(Yi7 opcode)Yhe(Ygx opcode) (Yagz opcode)site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys
(Yn _ _ _ _ _ _ Dispatch LocalHit)U P Time Floor Order
(conj(proj1(proj2(YauH opcode Op)))(ex_intro _ _(Ycoo opcode Op)))Mh Fr Js Orig Price Tail Mark).
exists f,args,p,ls,rt;exact(conj Here(conj Enter(conj Cold Bad))).
Qed.
End Qbgj.

Module Qbrt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa25 Qa5z QWp Qalb Qbgj Qatm QKJ QUK Qas Qxq QY QT Qkb Qfq Qb8 Qan QZ Qap QCX Qbu Qgx Qaj Qkl QyH QQ Qa6 Qgf Qab Qai Qan0 Qao QJ Qac Qag Qaa QN QbCZ QG Qy8 Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition Yj37(h:S)f0 ev:Prop:=
forall site x,reached(before_mark YbU(Yh f0))h site x ->price_leaf site=true ->
~Yb3U ev bs pl rows n bo arr tx log builder msg fence first site x.

Theorem YbvJ input ctxt s0 k sys h op ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->mapped h ->Yl h=Yl s ->Y7 s ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YG ev ->Yaw s ev rec ->Yj37 h f0 ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op Mh E Arena Root Ix Fr Live0 site x At Mark.
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(proj1(Yaa7 op Op))
h x site(proj1 Mh)At Mark)as(mid & Price & Tail).
assert(Entry:YlM h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)
(conj(YIR bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
Live0 Root)Ix)). }
destruct(Yaxf op h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(YdNq input ctxt s0 k sys h mid x f0 YbU(Ygx op) (paid_tail op)
site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order
(proj2(Yaa7 op Op))Mh Fr Js Orig Price Tail Mark).
Qed.
End Loss.

Lemma YcnP input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
YG ev ->w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(before_mark YbU(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec /\Yj z ev 32=Yj x ev 32.
Proof.
intros D start main Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(Ycz x ev rec St)as Low.
split.
2:{ unfold Yj.
assert(Bound:w2n rec<=w2n(ev+n2w 32)%w).
{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YaYD input ctxt s0 k sys sys en z target v(ev+n2w 32)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run). }
intros i I;unfold Yj.
assert(Bound:w2n rec<=w2n(rec+n2w i)%w)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
exact(YaYD input ctxt s0 k sys sys en z target v(rec+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End Qbrt.

Module QbX5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QaeS Qcaz Qaf6 QWp QarQ Q6R Qbrt QSD QaeR Qalb QaaU QKJ Q8M QPW QaAU QaZ6 QUK QWK Qvg Qas Qxq QY QT Qkb QXl QGP Qb8 Qan Qap QbV Qbu QaE Qgx QbQ Qaj QaD Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa QN QG Qy8 Qam Qact Qaw Qa7.
Import Qbv QZ QaV.
Import QLy QUu.
Import Qaxv.
Import QhE Qel QDj.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition Ydpq(h:S)early second ev rec watch:Prop:=
Y1H(creation_cut early second)h(fun x=>Live ev rec watch x /\record_words s x rec).

Definition Yidd(h:S)second ev rec watch:Prop:=
forall site f args,(second=false /\f=strlit "get_account") ->YJ site f args ->
forall x p ls rt v z,reached(creation_prefix second)h site x ->
Live ev rec watch x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yaf v ->
Live ev rec watch z /\record_words x z rec.

Lemma YfJ1(start h pre:S)early second r ev rec watch:
code start=Yi ->
reached QG.entry_call start
(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
mapped h ->Yl h=Yl s ->
evaluate(creation_cut early second,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yel ev rec watch ->Yen ev rec watch ->cellP s ev rec watch(memory s watch) ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ydpq h early second ev rec watch ->Yidd h second ev rec watch ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Pair Extra.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

set(a:=watch)in *.
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(YaTR s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h early second Mh _ Pair h r pre(reached_root _ _)InitH Run Flow).
intros site f args Name Here x p ls rt v z Visit(I0 & Rx)Enter Body Good.
assert(Lift:exists q,reached(creation_prefix second)h q x /\YJ q f args).
{ destruct early;[exact(YgN YKv _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|Other].
2:{ destruct(Extra site f args Other Here x p ls rt v z Visit I0 Enter Body Good)as(Lz & W).
exact(conj Lz(YpK s x z rec Rx W)). }
subst f.
{ destruct(YgN YiY _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(YpK s x z rec Rx);exact(Y1T start x z site' ev rec args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End QbX5.

Module Qbru.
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
Import QaA Qavd Qbt5 QGm QY QzN QKl Qqa Qp7 QoU QaxW Qf7 QaD Qj8 QdL Qbf QaG QN Qaq Qar.
Import QaBF QDj QSD Qaf6 Qkh QKJ Qb9 QaAU QcH QjB Quw Qas Qap QaV QaE Qan Qad QFC Qb8 QsG QhE Qk5 QbQ Qaw Qnq QQd QaVX QaO QaT Qeu Qng Qbm Qa9 Qkl QaeS Qae Qcf QZ QbA.
Import QPl QctS QcZ8 QcHn Qvg QWp Q8M QbX5 QLy Qbih Qbdw QQ QJ QU Qab Qaa.
Open Scope N_scope.
Local Opaque Yi evaluate.


Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YF<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YH<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem YbZw x z hp stop:
fresh_output x z hp stop ->Live x ->Live z.
Proof.
intros Out((((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) & W).
destruct(YbZA x z hp stop ev rec Out Fr Gap s watch Level Cell Buf Ga)as(CellZ & Bz & Az & Wz).
assert(St:Ya0 z ev rec)by exact(proj1(proj1 CellZ)).
destruct(Yf1Q x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor Tables Links)
as(Tz & Lz & Res & Fields).
split;[|exact(YpK s x z rec W Wz)].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(YpL s x z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(YpA s x z ev msg Target Fields))).
split.
+ intros L Seed.
exact(fresh_rows x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor
address lo L Before After(Rows L Seed)).
+ destruct Layout as(ws & item & L & Work & _ & _ & _ & C & _).
intros w q key K.
exact(Yf1j x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor s start ws item kb
Work C w q key K(Cache w q key K)).
Qed.

Definition YaIV(h:S)second:Prop:=
forall k size f args x hp en b ls rt val z,
fills_output k size f args=true ->
reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->
Live x ->Yo x hp ->w2n(Yaa hp size)<=w2n Yy ->
w2n hp+w2n size<=w2n(Yaa hp size) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(Yaa hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->Ya en k hp ->
QJ.entry_call en f args b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->
fresh_output x z hp(Yaa hp size).

Theorem YfxR h early second:
mapped h ->YaIV h second ->
Ydpq s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch.
Proof.
intros M Steps;apply(Yasn _ h Live M).
intros k size f args x hp en b ls rt val z Fill Visit I H Max Room Mem Gl D B Key Enter Run.
refine(YbZw x z hp(Yaa hp size)_ I).
refine(Steps k size f args x hp en b ls rt val z Fill(Qaxv.YaNn early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(Yc7 x hp q H Q)as ->;exact Bound.
Qed.
End Prefix.
End Qbru.

Module Qa61.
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
Import QaA Qavd Qbt5 QGm QY QzN QKl Qqa Qp7 QoU QaxW Qf7 QaD Qj8 QdL Qbf QaG QN Qaq Qar.
Import QaBF QDj QSD Qaf6 Qkh QKJ Qb9 QaAU QcH QjB Quw Qas Qap QaV QaE Qan Qad QFC Qb8 QsG QhE Qk5 QbQ Qaw Qnq QQd QaVX QaO QaT Qeu Qng Qbm Qa9 Qkl QaeS Qae Qcf QZ QbA.
Import alist.
Import extra.
Import QPl Qbih Qbdw Qy3 Qmt Qla QhF Qbc QJ QU QQ.
Import QbjO Qbru QLy Qaxv QbX5 QT Qjr QbY Qah Qab Qaa QWp.
Open Scope N_scope.
Local Opaque Yi evaluate.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).

Lemma YaUu(h en:S)second site:
mapped h ->Scratch h ->reached(creation_prefix second)h site en ->Scratch en.
Proof.
intros M(St & Pad & Bounds)R.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")YRw(creation_prefix second)=true /\
keeps_key(strlit "keccak_pad")YRw(creation_prefix second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yam _ _ Cs _ h site en(proj1 M)(proj1 Q)R))as A.
pose proof(proj2(Yam _ _ Cp _ h site en(proj1 M)(proj2 Q)R))as B.
unfold YbY;rewrite A,B;auto.
Qed.

Definition YdgZ(fn:decl 64):Prop:=
forall(e z:S)hp stop ret,
mapped e ->Scratch e ->Yo e stop ->aligned 3 stop ->
w2n YF<=w2n hp ->w2n hp+24<=w2n stop ->w2n stop<=w2n Yy ->
Ya e(strlit "out")hp ->
evaluate(Yh fn,e)=(Some(panSem.Return ret),z) ->writer_cells e z hp.

Theorem YbBV(s h:S)bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second:
mapped h ->Scratch h ->w2n YF<=w2n bs ->
YdgZ guestFn_compute_contract_address ->YdgZ guestFn_compute_create2_contract_address ->
YaIV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second.
Proof.
intros M Layout Floor OneAddr TwoAddr k size f args x hp en b ls rt val z Fill Visit I P Cap Room Mem Gl D B Key Enter Run.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YaUu h en second _ M Layout Visit)as ScratchE.
destruct(YaLU en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
refine(YaSR x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo e(Yaa hp size)).
{ change(Yo en(Yaa hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Low:w2n YF<=w2n hp).
{ destruct I as(((_ & _ & (Ix & _) & _) & _) & _).
destruct(YzW x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(q & old & fresh & warm & (H & _ & _ & T & F & A & Top & FH & _) & _).
pose proof(Yc7 x hp q P H)as Eq;subst q;clear - Floor T F A Top FH;lia. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(YaRu e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(OneAddr e z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Low Room Cap Dest Run).
- exact(TwoAddr e z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Low Room Cap Dest Run).
Qed.
End Qa61.

Module QcHq.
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
Import alist.
Import extra.
Import QT Qah ProtectedGlobal QN Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.


Definition helpers:=List.map strlit
["trap_with";"heap_mark";"heap_release";"alloc";"memcpy";"memzero";
"keccak256";"keccak_absorb_block";"keccak_f1600";"rlp_be_len";"rlp_put_be";
"rlp_header_len";"rlp_list_header_len";"rlp_write_header";"rlp_encode_bytes";
"rlp_encode_word";"rlp_encode_list_header"].
Definition allow f:=existsb(fun k=>bool_decide(k=f))helpers.

Fixpoint heap_only(q:prog 64):bool:=
match q with
|Seq a b|If _ a b=>heap_only a &&heap_only b
|While _ b|Dec _ _ _ b=>heap_only b
|DecCall _ _ f _ b=>allow f &&heap_only b
|panLang.Call None f _|panLang.Call(Some(None,None))f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f
|panLang.Call _ _ _=>false
|Assign Global dst _=>bool_decide(dst=strlit "heap_ptr")
|Assign Local _ _=>true
|_=>elementary_global_frame(strlit "heap_ptr")q
end.

Lemma Yf6Q k:k<>strlit "heap_ptr" ->
forall q,heap_only q=true ->keeps_key k allow q=true.
Proof.
intros Ne q;induction q;cbn[heap_only keeps_key elementary_global_frame];intro A;try discriminate A;try reflexivity;
try solve[auto|apply andb_true_iff in A;apply andb_true_iff;intuition].
- destruct v;[reflexivity|];apply bool_decide_spec in A;subst;apply bool_decide_spec;congruence.
- destruct o as[[[[[|]key]|][b|]]|];try discriminate A;now rewrite A.
Qed.

Definition Yf6L(item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allow(fst item)) ||heap_only(fst(snd(snd item))).
Lemma YhxN:
forallb Yf6L(functions guestAst)=true /\
heap_only(Yh guestFn_compute_contract_address)=true /\
heap_only(Yh guestFn_compute_create2_contract_address)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ydg0 {F}(s t:state 64 F)fn hp r:
(fn=guestFn_compute_contract_address \/fn=guestFn_compute_create2_contract_address) ->
code s=Yi ->Yo s hp ->Yo t hp ->
evaluate(Yh fn,s)=(r,t) ->globals t=globals s.
Proof.
intros Kind C P T Run;apply fmap_ext;intro k.
destruct(decide(k=strlit "heap_ptr"))as[->|Ne];[exact(eq_trans T(eq_sym P))|].
destruct YhxN as(Closed & A & B).
assert(Ok:forallb(Qah.entry_ok k allow)(functions guestAst)=true).
{ apply forallb_forall;intros item I;pose proof(proj1(forallb_forall _ _)Closed item I)as H.
unfold Yf6L in H;unfold Qah.entry_ok;apply orb_true_iff in H;apply orb_true_iff.
destruct H as[H|H];[now left|right;now apply Yf6Q]. }
exact(Yao k allow Ok(Yh fn,s)C
(Yf6Q k Ne(Yh fn)ltac:(destruct Kind as[->| ->];assumption))r t Run).
Qed.
End QcHq.

Module QciP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.

Import Qayh QaB QT QbCP QbNT QbXp QU Qbd Qlt QZ Qdw QaL Qa0 Qee Qff QbY QaP Qat Qc2 Ql6 Qfk QN QaX QMr Qgk Qad Qam QSK QSJ Qav Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition YbLo(frame:heap_assertion)(base:word 64):=
forall a,cells frame a ->w2n a+8<=w2n base \/ w2n Yy<=w2n a.

Theorem YkBZ {F}(s t:state 64 F)h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->YbLo frame h ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(YcL7,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit(St & Pad & As & Ap & Left & Right)Out Mark Room High Low Sep Own Run.
rewrite(proj1 Yejo)in Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & result & z & last & [= <-] & Lookup & Allocate & Tail & ->).
unfold lookup_code in Lookup;rewrite C,Yet in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(YdK st z(n2w 32)result C eq_refl Allocate)as(p & H & Bound & Lim & -> & Mem & G)end.
change(Yo s p)in H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
specialize(Bound Fit);change(w2n h+32<=w2n(Yaa h(n2w 32)))in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in Tail end.
apply(YfGN b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)| | |apply YaS|
apply Yav;[discriminate|exact Out]|apply Yav;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(Yaa h(n2w 32)));lia.
- unfold YxZ,Yh8,YnM;repeat split;intros a Cell[L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b)with(memory z);rewrite Mem;exact Own.
Qed.

Lemma YkB4 {F}(s t:state 64 F)buf width:
code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w width) ->
1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(YcL8,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n buf \/ w2n buf+18<=w2n a ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s Ybpz=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width)))in Hl;unfold Ybpz;cbn[eval extra.OPT_MMAP];rewrite(Ybc _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[Ybpz;loc "payload"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(loc "payload"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Ybx2 st z dst rv C ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Body)as(k & K & _ & G & Mem)end.
split;[exact G|intros a L;apply Mem;lia].
Qed.

Theorem YkB3 {F}(s t:state 64 F)buf payload h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "buf")buf ->Ya s(strlit "payload")payload ->Ya s(strlit "out")out ->
Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf+64<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->YbLo frame buf ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Ydoe,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & result & z & last & Args & Look & Measure & Next & ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(loc "payload")=Some(ValWord payload))in P;rewrite P in Args;injection Args as <-.
rewrite C in Look;pose proof(YaAf YaRP Ya9J(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s))z _ C Measure)as Data.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(L:Ya entry(strlit "payload_len")payload)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycro entry z payload result C L Measure)as(width & Small & ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Cb:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
destruct(YaB YcL8 _ _ _ _ eq_refl Next)as(u & Store & Tail).
destruct(YkB4 b u buf width Cb ltac:(apply Yav;[discriminate|exact Buf])ltac:(apply YaS)Small BufRoom Store)as(G & Keep).
assert(Gu:globals u=globals s)by exact(eq_trans G(f_equal snd Data)).
pose proof(Yhv _ _ _ _ Store)as Loc.
apply(YkBZ u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)Cb).
- unfold Yo;rewrite Gu;exact Hp.
- exact Fit.
- unfold YbY;rewrite Gu;exact Layout.
- unfold Ya;rewrite Loc;apply Yav;[discriminate|exact Out].
- unfold Ya;rewrite Loc;apply Yav;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(holds_local frame(memory b) (memory u));[intros a A;apply Keep;specialize(Low a A);lia|].
change(holds frame(memory z));rewrite(f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.

Theorem YkB9 {F}(s t:state 64 F)p buf h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->Ya s(strlit "out")out ->
Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n p<=w2n buf+30 ->w2n p+9<=dimword 64 ->w2n buf+64<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->YbLo frame buf ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Yejq,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(YaB YcMa _ _ _ _ eq_refl Run)as(v & Call & Rest).
destruct(YaB cursor_advance _ _ _ _ eq_refl Rest)as(u & Advance & Pay).
assert(Emit:evaluate(YXq(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq YcMa cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(YbmM s u p(loc "nonce")C P Pr Emit)as(n & Bound & NextP & G & Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay)as(val & last & Sub & Tail & ->).
destruct(Yxb _ _ _ _ Sub)as(payload & ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit)C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
apply(YkB3 b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(Yo u h);unfold Yo;rewrite G;exact Hp.
- change(YbY u st pad frontier);unfold YbY;rewrite G;exact Layout.
- apply Yav;[discriminate|];unfold Ya;rewrite(Ybl(strlit "buf") (YXq(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply YaS.
- apply Yav;[discriminate|];unfold Ya;rewrite(Ybl(strlit "out") (YXq(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Out.
- apply Yav;[discriminate|];unfold Ya;rewrite(Ybl(strlit "mark") (YXq(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(holds_local frame(memory s) (memory u));[intros a L;apply Writes;specialize(Low a L);lia|exact Own].
Qed.

Theorem YkBP {F}(s t:state 64 F)buf h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->Ya s(strlit "out")out ->
Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->
w2n buf+64<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->YbLo frame buf ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Yejn,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & result & z & last & Args & Look & Encode & Next & ->).
set(p:=(buf+n2w 9)%w)in *.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(loc "addr"))as[arg|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yq;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ya9A entry z p(n2w 20)result C D Nn ltac:(vm_compute;discriminate)ltac:(lia)Encode)as(k & Bound & -> & G & Writes).
change(1<=k<=21)in Bound.
destruct(YaB cursor_advance _ _ _ _ eq_refl Next)as(u & Advance & Tail).
destruct(YaS8 s z u p k P Advance)as(NextP & Gu & Mu).
assert(Glob:globals u=globals s)by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode)C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
apply(YkB9 u last(p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold Yo;rewrite Glob;exact Hp.
- unfold YbY;rewrite Glob;exact Layout.
- unfold Ya;rewrite(Ybl(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yav;[discriminate|exact Buf].
- unfold Ya;rewrite(Ybl(strlit "out")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yav;[discriminate|exact Out].
- unfold Ya;rewrite(Ybl(strlit "mark")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yav;[discriminate|exact Mark].
- rewrite Mu;apply(holds_local frame(memory s) (memory z));[intros a L;apply Writes;specialize(Low a L);lia|exact Own].
Qed.

Theorem YgQe {F}(s t:state 64 F)hp out st pad frontier ret frame:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->YbLo frame hp ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Yh guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\Yo t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 L0)as ->.
destruct(Yly(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ E0)as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite(C:code m=Yi),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(YdK a z(n2w 64)tmp C eq_refl Allocate)as(base & At & Space & Lim & -> & Mem & Glob)end.
change(Yo s base)in At;unfold Yo in At,Hp;rewrite Hp in At;injection At as <-.
specialize(Space Fit);set(h:=Yaa hp(n2w 64))in *;change(w2n hp+64<=w2n h)in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a)in * end.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v & end_ & V & Tail & ->).
assert(Buf:Ya b(strlit "buf")hp)by apply YaS.
change(eval b(increment(strlit "buf")(n2w 9))=Some v)in V;rewrite(Ybc _ _ _ _ Buf)in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a)in * end.
apply(YkBP u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
- unfold Yo;change(globals u)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St & Pad & Rest);unfold YbY;change(globals u)with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply Yav;[discriminate|exact Buf].
- apply YaS.
- repeat(apply Yav;[discriminate|]);exact Out.
- unfold u,b,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016)in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u)with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End QciP.

Module QduG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.

Import QJ6 QaB QciP QT QbCP QU Qbd QaL QlM Q3z Qa0 Qee Qff QbY Qat Qc2 QN Qad QcN Qae Q55.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Definition Ydo4:=match find_binding(strlit "h")(Yh guestFn_compute_create2_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition Yekv:=match Ydo4 with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition YfIO:=discard "keccak256"[loc "buf";Const(n2w 85);loc "h"].
Lemma YfIN:Ydo4=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]Yekv /\
Yekv=Seq YfIO(Seq Ydoc(YcoL(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem Yic0 {F}(s t:state 64 F)ret st pad h out mark frame:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "h")h ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->YxZ frame st pad h ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Yekv,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 YfIN)in Run.
destruct(YaB YfIO _ _ _ _ eq_refl Run)as(u & Hash & After).
destruct(YaB Ydoc _ _ _ _ eq_refl After)as(v & Copy & Done).
unfold YcoL in Done;destruct(YaB(discard "heap_release"[loc "mark"])_ _ _ _ eq_refl Done)as(z & Release & Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)as Cv.
destruct(Ydyv s u _ _ _ C Hash)as(len & Len).
pose proof(YbmN s u(loc "buf") (Const(n2w 85)) (loc "h")st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own)as Hashed.
pose proof(Yhv _ _ _ _ Hash)as Lu;pose proof(Yhv _ _ _ _ Copy)as Lv.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite Lu;exact Out).
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v(loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20))out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Ro Copy)as Writes.
destruct(Yabp v z mark Cv Mv Release)as(_ & Mem & G).
apply YaDL in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(YaHj u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YicZ {F}(s t:state 64 F)h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->YbLo frame h ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Ydo4,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit(St & Pad & As & Ap & Left & Right)Out Mark Room High Low Sep Own Run.
rewrite(proj1 YfIN)in Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & result & z & last & [= <-] & Lookup & Allocate & Tail & ->).
unfold lookup_code in Lookup;rewrite C,Yet in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(YdK st z(n2w 32)result C eq_refl Allocate)as(p & H & Bound & Lim & -> & Mem & G)end.
change(Yo s p)in H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
specialize(Bound Fit);change(w2n h+32<=w2n(Yaa h(n2w 32)))in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in Tail end.
apply(Yic0 b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)| | |apply YaS|
apply Yav;[discriminate|exact Out]|apply Yav;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(Yaa h(n2w 32)));lia.
- unfold YxZ,Yh8,YnM;repeat split;intros a Cell[L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b)with(memory z);rewrite Mem;exact Own.
Qed.
End QduG.

Module Qc0a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.

Import QaB QciP QduG QU QZ QaL Q3z Qa0 Qee Qff QBF QbY Qbc Qc2 ProtectedGlobal QN Qad QO6 Qae Q55.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Lemma YfHd {F}(s t:state 64 F)args:
code s=Yi ->evaluate(discard "memcpy" args,s)=(None,t) ->globals t=globals s.
Proof.
intros C E;apply fmap_ext;intro key.
assert(K:routine_keeps_global key 3(strlit "memcpy")=true)by(vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(Yvk key 3)(discard "memcpy" args)K s t None C E).
Qed.

Definition Yfxy:=StoreByte(loc "buf")(Const(n2w 255)):prog 64.
Definition Yfxw:=discard "memcpy"[increment(strlit "buf")(n2w 1);loc "addr";Const(n2w 20)].
Definition YfxA:=discard "memcpy"[increment(strlit "buf")(n2w 21);loc "salt";Const(n2w 32)].
Definition Yfxz:=discard "keccak256"[loc "code";loc "n";increment(strlit "buf")(n2w 53)].
Definition Yfxx:=Seq Yfxy(Seq Yfxw(Seq YfxA(Seq Yfxz Ydo4))).

Lemma YhP1 {F}(s t:state 64 F)buf h mark out st pad frontier ret frame:
code s=Yi ->Yo s h ->w2n h<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "buf")buf ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->
w2n out+20<=dimword 64 ->w2n buf+96<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->YbLo frame buf ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Yfxx,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Cap Layout Buf Out Mark Room Size High Low Sep Own Run.
unfold Yfxx in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yfxy,s))as[[o|]u]eqn:Byte;[injection Run as -> _;exact(False_rect _(YdbC _ _ _ _ _ Byte))|].
rename Run into R1.
destruct(YaB Yfxw _ _ _ _ eq_refl R1)as(v & Addr & R2).
destruct(YaB YfxA _ _ _ _ eq_refl R2)as(w & Salt & R3).
destruct(YaB Yfxz _ _ _ _ eq_refl R3)as(x & Hash & Tail).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Byte)C)as Cu.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Addr)Cu)as Cv.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Salt)Cv)as Cw.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cw)as Cx.
destruct(YDQ(loc "buf") (Const(n2w 255))s u buf(w2n buf)1 Buf ltac:(lia)Byte)as(Lu & Gu & Wu).
pose proof(eq_trans(Yhv _ _ _ _ Addr)Lu)as Lv.
pose proof(eq_trans(Yhv _ _ _ _ Salt)Lv)as Lw.
pose proof(eq_trans(Yhv _ _ _ _ Hash)Lw)as Lx.
pose proof(eq_trans(YfHd _ _ _ Cu Addr)Gu)as Gv.
pose proof(eq_trans(YfHd _ _ _ Cv Salt)Gv)as Gw.
pose proof(eq_trans(Ycqs _ _ _ _ Cw Hash)Gw)as Gx.
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite Lu;exact Buf).
assert(Bv:Ya v(strlit "buf")buf)by(unfold Ya;rewrite Lv;exact Buf).
assert(Bw:Ya w(strlit "buf")buf)by(unfold Ya;rewrite Lw;exact Buf).
pose proof(w2n_lt h)as Hlim.
assert(P1:w2n(buf+n2w 1)%w=w2n buf+1)by(apply Yq;lia).
assert(P2:w2n(buf+n2w 21)%w=w2n buf+21)by(apply Yq;lia).
assert(P3:w2n(buf+n2w 53)%w=w2n buf+53)by(apply Yq;lia).
pose proof(copy_call_range u v _(loc "addr") (Const(n2w 20))_ 20 Cu(Ybc _ _ _(n2w 1)Bu)eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Addr)as Wv.
pose proof(copy_call_range v w _(loc "salt") (Const(n2w 32))_ 32 Cv(Ybc _ _ _(n2w 21)Bv)eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Salt)as Ww.
apply(YicZ x t h mark out st pad frontier ret frame);[exact Cx| |exact Cap| | | |exact Room|exact High| |exact Sep| |exact Tail].
- unfold Yo;rewrite Gx;exact Hp.
- unfold YbY;rewrite Gx;exact Layout.
- unfold Ya;rewrite Lx;exact Out.
- unfold Ya;rewrite Lx;exact Mark.
- intros a A;specialize(Low a A);lia.
- destruct(Ydyv w x _ _ _ Cw Hash)as(n & Nn).
assert(K:YbY w st pad frontier)by(unfold YbY;rewrite Gw;exact Layout).
destruct K as(St & Pad & As & Ap & Left & Right);pose proof(w2n_lt frontier).
refine(YbmN w x _ _ _ st pad(buf+n2w 53)%w n Cw St Pad(Ybc _ _ _ _ Bw)Nn As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash frame _ _).
+ unfold YxZ,Yh8,YnM;repeat split;intros a A[L R];specialize(High a A);specialize(Low a A);lia.
+ apply(holds_local frame(memory s) (memory w));[|exact Own].
intros a A;specialize(Low a A);rewrite Ww,Wv,Wu;[reflexivity|lia..].
Qed.
End Qc0a.

Module Qbrv.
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
Import alist.
Import extra.
Import Qa61 QcHq QciP Qan Qee QN Q7m Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Definition YYX(hp a:word 64):Prop:=
w2n YF<=w2n a /\ (w2n a+8<=w2n hp \/ w2n Yy<=w2n a).

Theorem Ybdd:YdgZ guestFn_compute_contract_address.
Proof.
intros e z hp stop ret(C & _)Layout H _ Floor Room Cap Out Run.
set(frame:=Y4p(YYX hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(YgQe e z stop hp Yc3 Yc2
YF ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))
ltac:(intros a A;change(YYX hp a)in A;unfold YYX in A;lia)
ltac:(intros a A D;change(YYX hp a)in A;unfold YYX in A;unfold YnM in D;lia)
ltac:(intros a A;reflexivity)Run)as(Keep & Ptr).
split;[exact(Ydg0 e z _ stop _(or_introl eq_refl)C H Ptr Run)|].
change(forall a,YYX hp a ->memory z a=memory e a)in Keep.
split;intros a;unfold YYX in Keep;change(w2n Yy)with scratchStart in *;intros;apply Keep;lia.
Qed.
End Qbrv.

Module Qbub.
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
Import alist.
Import extra.
Import Qa61 QcHq QciP Qc0a Qbrv QT QU Qbd Qan Qdw QaL Qee QbY Qat Qfk QN Q7m Qad Qam Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem YfIR {F}(s t:state 64 F)hp out st pad frontier ret frame:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad frontier ->
Ya s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->YbLo frame hp ->
Yh8(cells frame)(YnM(w2n out)20) ->holds frame(memory s) ->
evaluate(Yh guestFn_compute_create2_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\Yo t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 L0)as ->.
destruct(Yly(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in * end.
destruct(Ya8 _ _ _ _ _ _ _ _ E0)as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite(C:code m=Yi),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(YdK a z(n2w 96)tmp C eq_refl Allocate)as(base & At & Space & Lim & -> & Mem & Glob)end.
change(Yo s base)in At;unfold Yo in At,Hp;rewrite Hp in At;injection At as <-.
specialize(Space Fit);set(h:=Yaa hp(n2w 96))in *;change(w2n hp+96<=w2n h)in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a)in * end.
apply(YhP1 b last hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
- unfold Yo;change(globals b)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St & Pad & Rest);unfold YbY;change(globals b)with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply YaS.
- repeat(apply Yav;[discriminate|]);exact Out.
- unfold b,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- exact Space.
- exact High.
- exact Low.
- exact Sep.
- change(memory b)with(memory z);rewrite Mem;exact Own.
- exact Next.
Qed.

Theorem Ybdc:YdgZ guestFn_compute_create2_contract_address.
Proof.
intros e z hp stop ret(C & _)Layout H _ Floor Room Cap Out Run.
set(frame:=Y4p(YYX hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(YfIR e z stop hp Yc3 Yc2
YF ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))
ltac:(intros a A;change(YYX hp a)in A;unfold YYX in A;lia)
ltac:(intros a A D;change(YYX hp a)in A;unfold YYX in A;unfold YnM in D;lia)
ltac:(intros a A;reflexivity)Run)as(Keep & Ptr).
split;[exact(Ydg0 e z _ stop _(or_intror eq_refl)C H Ptr Run)|].
change(forall a,YYX hp a ->memory z a=memory e a)in Keep.
split;intros a;unfold YYX in Keep;change(w2n Yy)with scratchStart in *;intros;apply Keep;lia.
Qed.
End Qbub.

Module QcHr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbe Qbub Qbrv Qa5y Qbih QLy Q0F QbjO Qaxv QVK Qah QU Qarq Qiu Qqa Qan Qbu QbY QUu QaM QQ Qbp Qab QJ Qjr QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).

Definition Ydlm second:=Yama(YS2 second).
Definition ca_fn second:=if second:bool then strlit "compute_create2_contract_address" else strlit "compute_contract_address".
Definition Yefc second:=match Ydlm second with Seq(panLang.Call _ _ args)_=>args|_=>[]end.
Definition ca_rest second:=match Ydlm second with Seq _ rest=>rest|_=>panLang.Skip end.

Lemma YhSr second:
Ydlm second=Seq(panLang.Call(Some(None,None))(ca_fn second)(Yefc second))(ca_rest second) /\
fills_output(strlit "ca")(n2w 24)(ca_fn second)(Yefc second)=true /\
arithmetic_read_only(arithmetic_reader 5)(before_mark YiY(ca_rest second))=true.
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.

Theorem YhxV(en u:S)ca second:
let stop:=Yaa ca(n2w 24)in
mapped en ->Scratch en ->Yo en stop ->w2n YF<=w2n ca ->
w2n ca+24<=w2n stop ->w2n stop<=w2n Yy ->Ya en(strlit "ca")ca ->
caller_path YiY(YBE second)u(Ydlm second)en ->
writer_cells en u ca.
Proof.
intros stop M ScratchEn Hp Floor Room Cap Key Path.
destruct(YhSr second)as(Shape & Fill & Check).
rewrite Shape in Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(mid & Write & Tail).
destruct(Yz9 _ _ _ _ _ Tail)as(last & End & SF).
pose proof(YP _ _ _ _ Write M)as Mm.
pose proof(Ydf _(YbP 5)_ Check mid last _(proj1 Mm)End)as Same.
assert(Mem:memory u=memory mid)by(exact(eq_trans(eq_sym(f_equal(@memory _ _)SF))(f_equal fst Same))).
assert(Gl:globals u=globals mid)by(exact(eq_trans(eq_sym(f_equal globals SF))(f_equal snd Same))).
unfold writer_cells;rewrite Mem,Gl.
rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock en=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:QJ.entry_call en(ca_fn second)(Yefc second)p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
destruct(YaLU en _ _ _ _ ca p l sh(proj1 M)Fill Key Ent)as([(Bad & _)|(_ & [(_ & ->)|(_ & ->)])] & Dest).
- vm_compute in Bad;discriminate Bad.
- exact(Ybdd(set_locals l(dec_clock en))z ca stop val M ScratchEn Hp(Ymq ca _)Floor Room Cap Dest Body).
- exact(Ybdc(set_locals l(dec_clock en))z ca stop val M ScratchEn Hp(Ymq ca _)Floor Room Cap Dest Body).
Qed.


Theorem Yeax(h u prior pre:S)ca second:
mapped h ->Scratch h ->
caller_path YiY(YBE second)u(creation_body second)h ->
evaluate(creation_cut true second,h)=(None,prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->
Yo prior ca ->w2n YF<=w2n ca ->w2n ca<=w2n Yy ->
Yo pre(Yaa ca(n2w 24)) /\
(forall q,w2n YF<=w2n q ->w2n q+8<=w2n ca ->memory pre q=memory prior q) /\
(forall q,scratchStart<=w2n q ->memory pre q=memory prior q).
Proof.
intros M ScratchH Path Cut Exec Hp Floor Bound.
destruct(Yefe h u second M Path)as(x & z & key & To & Ptr & Mem & New & Room & Limit & Tail & _ & Visit).
destruct(Yz9 _ _ _ _ _ To)as(a & Ea & Fa).
rewrite Yefd,Cut in Ea;injection Ea as <-.
destruct(Yz9 _ _ _ _ _ Path)as(b & Eb & Fb).
change(evaluate(creation_prefix second,h)=(None,b))in Eb;rewrite Exec in Eb;injection Eb as <-.
assert(key=ca)by(exact(Yc7 prior ca key Hp ltac:(unfold Yo;rewrite(f_equal globals Fa:globals prior=globals x);exact Ptr))).
subst key.
set(en:=set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z))in *.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Layout:Scratch en).
{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")YRw(creation_body second)=true /\
keeps_key(strlit "keccak_pad")YRw(creation_body second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yam _ _ Cs _ h _ en(proj1 M)(proj1 Q)Visit))as A.
pose proof(proj2(Yam _ _ Cp _ h _ en(proj1 M)(proj2 Q)Visit))as B.
unfold YbY;rewrite A,B;exact ScratchH. }
assert(Key:Ya en(strlit "ca")ca)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YhxV en u ca second Me Layout New Floor(Room Bound)Limit Key Tail)as(G & Low & High).
split.
- unfold Yo;rewrite(f_equal globals Fb:globals pre=globals u),G;exact New.
- rewrite(f_equal memory Fb:memory pre=memory u),(f_equal memory Fa:memory prior=memory x),<-Mem.
split;assumption.
Qed.
End QcHr.

Module QaJS.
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

Import QaEH Quj Qbwz QaKF QaMW QLx QGm QY QU QeO Qel Qfq QeJ Qga QaK QZ QaxW QbQ QR8 QaV Qbr Q1w Q19 Qaco QQ QbS Qbp Qt3 QaH Qsl QJ Qac Qag QeX QjA QiU Qaa QaR QN QG Qay Qet QhH Qad Qaw.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.


Definition YaIj {F}(a z:state 64 F)ev rec tail l(hp:word 64):=
xinv ev rec tail l z /\
(forall b len,Yef z ev b len ->Yef a ev b len) /\
exists top,Yo z top /\ Yauh a z l(w2n hp)top.

Lemma YhXK {F}(a u out:state 64 F)root stack ev rec tail l(hp:word 64)exn:
mapped u ->nested_frames root stack((ev,rec)::tail) ->YaIj a u ev rec tail l hp ->
FLOOKUP(locals u)(strlit "err")=Some exn ->evaluate(Yve,u)=(None,out) ->
YaIj a out ev rec tail l hp.
Proof.
intros Mu N(Xu & Back & top & Htop & Origin)Er Handler.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YbS2 u out root stack ev rec tail l exn Mu N Xu Er Handler)as Xo.
destruct(Yg9 u out exn(proj1 Mu)Er Handler)as(err & ls & u' & v & -> & Arg & Body & End).
set(entry':=set_locals ls(dec_clock u))in *.
pose proof Xu as(((Evu & Curu & Emu & _) & _ & _) & _).
destruct(Ynl entry' u' ev rec err v(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mu Emu Evu Curu Fe Gap Arg Body)as(Keys & Keep).
pose proof(Ycz u ev rec(proj1 Xu))as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x /\w2n x<w2n ev) \/w2n ev+280<=w2n x \/x=(ev+n2w 136)%w) ->Yen ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
(destruct X as[X|[X|[X|X]]];[rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite !Off in X by lia;lia])|].
intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(MemO:memory out=memory u')by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals u')by exact(f_equal(@globals 64 F)End).
pose proof Xu as(_ & ((tab & keys & nodes & ord & cp & size & stride & P136 & _ & Order & Log & Rb & Lh & _) & _) & _ & L).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
split;[exact Xo|split].
- intros b len Seg;apply Back;apply(YAS u out ev tab b len P136);[|intros i Ii|exact Seg].
+ rewrite MemO;apply Keep;apply Gen;right;right;right;reflexivity.
+ rewrite MemO;apply Keep;apply Gen;right;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- exists top;split.
+ unfold Yo;rewrite GO,(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact Htop.
+ apply(YcE4 a u out l _ top top Origin(N.le_refl _)).
destruct Log as(l0 & d & n & c & Slot & _ & _ & Upper & _).
rewrite L in Slot;injection Slot as <-. specialize(Lh l L).
intros i Ii;unfold Yj;rewrite MemO;apply Keep;apply Gen;right;left.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem YcrF {F}(start a out:state 64 F)root stack ev rec tail l op gas height bs tx msg fence first hp:
Ycn a bs tx msg fence first((ev,rec)::tail) ->
Yo a hp ->w2n hp<=scratchStart ->
(forall en owns,Yl en=Yl a ->YZ en bs tx msg fence first owns ->
YtC en ev rec tail ->YFi en ev l hp(Yac2 en hp bs tx msg owns tail)) ->
mapped start ->reached QG.entry_call start Yz a ->
160<=op<=164 ->eval a Yan=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yab a ev ->Y7 a ->Yj a ev 16=Word height ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->
Ydp a ev ->evaluate(Yz,a)=(None,out) ->
YaIj a out ev rec tail l hp.
Proof.
intros C H Hi Storage Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>YaIj a z ev rec tail l hp).
assert(Pcl:forall x y,Yl y=Yl x ->P x ->P y).
{ intros x y SF(X & Back & top & Htop & O).
split;[apply(Yhz x y root stack ev rec tail l N);[change(Yx(Yl y)=Yx x);rewrite SF;reflexivity|exact(f_equal(@memaddrs 64 F)SF)|exact X]|].
split;[intros b len Seg;apply Back;change(Yef(Yl x)ev b len);rewrite <-SF;exact Seg|].
exists top;change(Yo(Yl y)top /\Yauh a(Yl y)l(w2n hp)top);rewrite SF;auto. }
set(en_d:=YaY a(n2w op)).
pose proof(Yis _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YbgV en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yl en=Yl a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(Yn _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Yhz a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen & Pen & _).
pose proof Sen as((Ev & _) & _).
assert(Bfen:Yab en ev)by exact(Yej a en ev MG Bf).
assert(Baen:Y7 en)by(unfold Y7,YaL in *;rewrite G;exact Ba).
assert(H16e:Yj en ev 16=Word height)by(unfold Yj in *;rewrite Mem;exact H16).
assert(G64e:Yj en ev 64=Word gas)by(unfold Yj in *;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y1p en ev rec l en).
{ split;[exact(conj Sen(Yazm en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(Ymo a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yo en hp)by(unfold Yo;rewrite G;exact H).
pose proof(Yk0 a en _ _ _ _ _ _ Mem G Dom Be C)as(owns & Ren & Res).
pose proof(YeGT start en root stack ev rec tail l hp bs tx msg fence first owns _ gas height Ms Root Men N Ren Hen Hi Pen Nt Nb Ev H16e G64e Gas)as PP.
pose proof(YeGP en hp bs tx msg fence first owns ev rec tail l Xen Bfen Baen Ren Hen)as Base.
assert(Lf:YaU o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)(Yac2 en hp bs tx msg owns tail)en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YbAR|]. exact(Storage en owns SFa Ren Pen). }
destruct(PP en o zz(reached_root _ _)(conj Base Init)Body Lf)as((Xz & Bfz & Baz & (Fz & Ff) & Kb & Kt & Dz & Bez & stop & Hst & Ast & Sp) & (_ & _ & _ & _ & _ & top & _ & Origin & d & n & c & Htop & _)).
split;[exact Xz|split].
- intros b len Seg;change(Yef(Yl a)ev b len);rewrite <-SFa.
destruct Pen as((tab & keys & nodes & ord & cp & size & stride & P136 & _) & _).
destruct(Ff ev rec(or_introl eq_refl)tab P136)as(K136 & Kh).
exact(YAS en zz ev tab b len P136 K136 Kh Seg).
- exists top;split;[exact Htop|].
change(Yauh(Yl a)zz l(w2n hp)top);rewrite <-SFa;exact Origin. }
destruct(YaQ YI Yz a)as(kk & W).
destruct(YgY a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof(Pcl z u eq_refl(Transfer z _ Run eq_refl))as U.
assert(Mu:mapped u)by exact(YP _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
exact(YhXK a u out root stack ev rec tail l hp exn Mu N U Er Handler).
Qed.


Theorem Yfm8 {F}(start a out:state 64 F)root stack ev rec tail l op gas height bs tx msg fence first hp:
Ycn a bs tx msg fence first((ev,rec)::tail) ->
Yo a hp ->w2n hp<=scratchStart ->
Yjs a bs tx msg fence first ev ->
mapped start ->reached QG.entry_call start Yz a ->
160<=op<=164 ->eval a Yan=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yab a ev ->Y7 a ->Yj a ev 16=Word height ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->
Ydp a ev ->evaluate(Yz,a)=(None,out) ->
YaIj a out ev rec[]l hp.
Proof.
intros C H Hi Res Ms Site Range Fetch M N X Bf Ba H16 G64 Gas Al Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct X as(S & (A & _) & B & L).
assert(X:xinv ev rec[]l a).
{ split;[exact S|split;[|exact(conj B L)]].
split;[exact A|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]. }
assert(C0:Ycn a bs tx msg fence first[(ev,rec)]).
{ destruct C as(owns & Rt & Keep);exists owns;split;[exact Rt|].
intros p r[I|[]];exact(Keep p r(or_introl I)). }
refine(YcrF start a out rec[]ev rec[]l op gas height bs tx msg fence first hp
C0 H Hi _ Ms Site Range Fetch M(single_frame ev rec Fe Gap)X Bf Ba H16 G64 Gas Al Call).
intros en owns Eq Rt Pen.
refine(YaoN en ev rec[]l bs tx msg fence first hp owns Pen _
(Ysf a en _ _ _ _ _ _ Eq Res)_ Rt _ Hi).
- change(Yj(Yl en)ev 88=panSem.Word l);rewrite Eq;exact L.
- intros l0 d c _ _ _ _ _ p r b len[].
- change(Yo(Yl en)hp);rewrite Eq;exact H.
Qed.
End QaJS.

Module QbX6.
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

Import QaJS QaMW QGm Qb9 QdL QaR QmP QeJ QY Qad Qaq Qar.
Open Scope N_scope.
Import ListNotations.

 
Lemma Yb8Z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm data len:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->
w2n hp<=w2n data ->24<=len ->w2n data+len<=w2n stop ->
w2n msg+176<=w2n data /\exists owns,YZ t bs tx msg fence first owns /\owns data len.
Proof.
intros(_ & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & _ & G & _)
(Pt & Al & Lim & B & T & Fm & M & H & Bs & Ts & Bl & Tr & Wa & (Ready & Peer) & Nd & _)Low Size End.
split;[lia|].
exists(fun b k=>b=data /\k=len);split;[|auto].
exists stop,old,fresh,warm;do 13(split;[assumption|]).
split.
- split;[|exact Peer]. intros r I;split;[exact(proj1(Ready r I))|].
intros b k c m(-> & ->)Seg;right.
pose proof(YOw s hp r c m(proj1(proj1 G r I))Seg);lia.
- split;[exact Nd|]. intros b k(-> & ->);lia.
Qed.

Lemma YkJK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm ev rec l:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->
Yb1 s t bs tx msg fence first ->
Yj s ev 88=panSem.Word l ->Yjs s bs tx msg fence first ev ->
YaIj s t ev rec[]l hp ->
Yj s l 16<>panSem.Word(n2w 1) ->
Yjs t bs tx msg fence first ev.
Proof.
intros Before After Keep L Res((_ & _ & _ & Slot) & _ & top & Ptr & O)Big l0 data c L0 D C Small Low.
rewrite Slot in L0;injection L0 as <-.
destruct(O data c D C Small)as[(D0 & C0)|(Floor & Span & _ & [Size|Tiny])];[| |contradiction].
- destruct(Res l data c L D0 C0 Small Low)as(A & owns & Rt & R).
split;[exact A|exists owns;exact(conj(Keep owns Rt)R)].
- pose proof(proj1 After)as H. unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
exact(Yb8Z s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm data(8*c)
Before After Floor ltac:(lia)Span).
Qed.

Import QoU QjA.

Lemma YeGU {F}(s t:state 64 F)ev rec l hp:
Yj s ev 88=panSem.Word l ->YaIj s t ev rec[]l hp ->
forall b len,YcJ t ev b len ->
YcJ s ev b len \/w2n hp<=w2n b.
Proof.
intros L((_ & _ & _ & Slot) & Back & top & _ & O)b len[Del|(l0 & c & S & D & C & Small & Low & E)].
- left;left;exact(Back b len Del).
- rewrite Slot in S;injection S as <-.
destruct(O b c D C Small)as[(D0 & C0)|(Floor & _)];[|now right].
left;right;exists l,c;auto 8.
Qed.

Lemma Yjxu {F}(s t:state 64 F)ev rec l hp r:
Yj s ev 88=panSem.Word l ->YaIj s t ev rec[]l hp ->
(forall c k,YV r c k ->w2n c+k<=w2n hp) ->
Yat(YcJ s ev)r ->Yat(YcJ t ev)r.
Proof.
intros L Range Below Old b len c k P Seg.
destruct(YeGU s t ev rec l hp L Range b len P)as[Prev|Low].
- exact(Old b len c k Prev Seg).
- right;specialize(Below c k Seg);lia.
Qed.
End QbX6.

Module Qbrw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLy Q0F QcHr QbX6 Qaxv Qiu Qqa Qan QbY QUu QaM Qnq QQd QdL QQ Qbp Qgf QaR QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).


Import alignment.



Theorem YaZc(h u prior pre:S)ca second bs pl rows n bo arr tx log builder msg fence first:
mapped h ->Scratch h ->
caller_path YiY(YBE second)u(creation_body second)h ->
evaluate(creation_cut true second,h)=(None,prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->
Yo prior ca ->w2n ca+24<=w2n(Yaa ca(n2w 24)) ->
w2n YF<=w2n bs ->
Yee prior bs pl rows n bo arr tx log builder msg fence first ->
Yee pre bs pl rows n bo arr tx log builder msg fence first ->
exists owns,YZ pre bs tx msg fence first owns /\owns ca 24.
Proof.
intros M ScratchH Path Cut Exec Hp Room Floor Ix Now.
destruct(YzW prior _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L & _).
pose proof(Yc7 prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_ & Al & Limit & BT & Th & Fm & Msg & Top & FH & _).
destruct(Yeax h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia)Limit)as(New & Low & High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' & _ & B' & _).
pose proof Now as(((endp & os & fs & ws & Pend & _ & Cap & _ & _ & _ & _ & _ & Bs & Ts & _) & _) & _).
pose proof(Yc7 pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a(N.le_trans _ _ _ Floor(YHe prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C))
(Ysq prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(Yqk prior pre bs pl rows n bo arr tx log builder msg fence first ca
(Yaa ca(n2w 24))old fresh warm L New(Ymq ca _)ltac:(lia)
(eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B))Keep)as After.
exact(proj2(Yb8Z prior pre bs pl rows n bo arr tx log builder msg fence first ca
(Yaa ca(n2w 24))old fresh warm ca 24 L After(N.le_refl _) (N.le_refl _)Room)).
Qed.
End Qbrw.

Module QduH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Qad QtZ QdN Qqa QgW Qcj QaG Q9n Q0N QbA Qar QZ QaE QY Qe0.
Open Scope N_scope.

 
Definition Ydjk {F}(s:state 64 F)tab ca :=
YanC(Y8(memory s)tab 48) (w2n(Y8(memory s)tab 80))ca.

Lemma YhBz {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b ca:
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yo s ca ->Ydjk s(Y8(memory s)ev 168)ca.
Proof.
intros(Tables & (floor & Rows) & A & B)Hp.
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables Rows A B)
as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
pose proof(Yc7 s ca hp Hp H)as Eq;subst hp.
destruct(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & Header & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
rewrite <-Pa;unfold Ydjk,YanC,Y8.
unfold Yj in Order,Cap;rewrite Order,Cap;cbn[theWord].
rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt ca);lia);exact End.
Qed.

Lemma YlJ5 {F}(s t:state 64 F)tab ca hp:
Ydjk s tab ca ->
(forall i,i=48 \/i=80 ->Yj t tab i=Yj s tab i) ->
aligned 3 ca ->Yo t hp ->w2n ca+20<=w2n hp ->
Ywu t tab ca.
Proof.
intros Above Keep Align H Room.
exists hp;split;[exact H|left;right;split;[|auto]].
unfold Ydjk,Y8 in *;unfold Yj in Keep.
rewrite(Keep 48(or_introl eq_refl)),(Keep 80(or_intror eq_refl));exact Above.
Qed.
End QduH.

Module Qbrx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbe Qbub Qbrv Qa5y Qbih QLy Q0F QbjO Qaxv QVK Qah QU Qarq Qiu Qqa Qan Qbu QbY QUu QaM QQ Qbp Qab QJ Qjr QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).


Import QcHr QduH QdN QtZ Qap Qbf QbA QZ QY Q9n Qar.
Import alignment.

Theorem YaUo(h u prior pre:S)ca second bs pl rows n bo arr tx log builder msg fence first ev a b:
mapped h ->Scratch h ->
caller_path YiY(YBE second)u(creation_body second)h ->
evaluate(creation_cut true second,h)=(None,prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->
Yo prior ca ->w2n ca+24<=w2n(Yaa ca(n2w 24)) ->YG ev ->w2n YF<=w2n bs ->
YcZ prior bs pl rows n bo arr tx log builder msg fence first ev a b ->
w2n bs<=w2n(Y8(memory prior)msg 152) ->
Yo pre(Yaa ca(n2w 24)) /\
Ywu pre(Y8(memory pre)ev 168)ca.
Proof.
intros M Layout Path Cut Exec Hp Room Fr Floor Link Handle.
pose proof(YhBz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Hp)as Above.
destruct Link as(Tables & (floor & Rows) & A & B).
destruct(YDx prior bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables Rows A B)
as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
pose proof(Yc7 prior ca hp Hp H)as Eq;subst hp.
destruct(proj1 Ra)as(Base & Width & Wide & Contents).
destruct(Ycu prior ca _ _ _ _ Contents Base Wide _ _(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
rewrite <-A,<-Pa in Handle.
destruct(Yeax h u prior pre ca second M Layout Path Cut Exec Hp ltac:(lia)Limit)as(New & Low & High).
assert(Eq:Y8(memory pre)ev 168=Y8(memory prior)ev 168).
{ unfold Y8;rewrite High;[reflexivity|].
destruct Fr as(L & R & _);change(w2n ev+280<=2965299200)in R.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Eq;split;[exact New|].
refine(YlJ5 prior pre _ ca _ Above _ Al New _).
- intros i J;unfold Yj;rewrite <-Pa;apply Low;rewrite Yq by(pose proof(w2n_lt ca);lia);lia.
- lia.
Qed.
End Qbrx.

Module QcHs.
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
Import extra.
Import alist.
Import Qnr QRe Qsy.
Theorem YfDZ {F}(s t:state 64 F)ev empty:
code s=Yi ->Ya s(strlit "empty")empty ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(YDS,s)=(None,t) ->
Yj t ev 216=Word(n2w 0).
Proof.
intros Code Local Ev Empty E.
destruct(YaQ YI YDS s)as(k & W).
destruct(YBG s t _ _ k E W)as(vs & p & ls & sh & rv & z & j & Args & L & Body & _ & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Local in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L.
destruct(_ && _)%bool eqn:Valid in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(YfTd entry z ev rv)end;try assumption.
unfold Ya;cbn[set_locals locals];vm_compute;reflexivity.
Qed.
End QcHs.

Module Qbry.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaJh QaPZ QaPg QY Q44 QU Qke Qarq QbF QaE QaM Qbp QN QbWQ QcHs.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.
Import lemmas.

Lemma YaUv(en x:S)ev:
code en=Yi ->YD en ev ->Ybd en ->
caller_path account_mark sender_site x Yby en ->
Yj x ev 216=panSem.Word(n2w 0).
Proof.
intros C Ev(w & Empty)Path.
rewrite YbyT in Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
pose proof(YcTL _ _ _ _ _ Guard)as ->.
destruct(YS3 _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & _ & P1).
destruct(YS3 _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & Emp & P2).
destruct(Qarq.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
unfold sender_read in P3.
destruct(YS3 _ _ _ _ _ _ _ _ P3 eq_refl)as(m & Read & P4).
destruct(YS3 _ _ _ _ _ _ _ _ P4 eq_refl)as(v & ReadAddr & Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
change(FLOOKUP(globals en)(strlit "evm_empty")=Some empty)in Emp.
rewrite Empty in Emp;injection Emp as <-.
refine(YfDZ(set_var(strlit "empty")(ValWord w)(set_var(strlit "call_data")cd en))
y ev w C _ Ev Empty Clear).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbry.

Module QaIQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qave QTz Qaf6 QGm Qb9 Qcj QY QaL Qvk Qf7 QbS Qap QZ Qma QbA Qcc Qbh QnQ.
Import Qa5w QaW0 Qa9G Quw Qa4l QKJ Qeq Qgw QpG QaE.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


 
Definition YzL(s t:S)ev(top:word 64):Prop:=
YoX s t ev /\record_words s t top /\
(forall l,Yj s ev 88=panSem.Word l ->
forall i,i=0 \/i=16 ->Yj t l i=Yj s l i) /\
forall i,List.In i[88;112;168;176] ->Yj t ev i=Yj s ev i.

Lemma Yd0K(s t:S)ev top bs tx msg fence first:
YzL s t ev top ->YG ev ->Ycp s ev top ->
Yb1 s t bs tx msg fence first ->
Yjs s bs tx msg fence first ev ->Yjs t bs tx msg fence first ev.
Proof.
intros(_ & _ & Keep & Slots) (_ & Roof & _) (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _)Pres R.
intros l' a c Slot Ptr Cap Small Low.
rewrite(Slots 88(or_introl eq_refl)),L in Slot;injection Slot as <-.
rewrite(Keep l L)in Ptr,Cap by auto.
destruct(R l a c L Ptr Cap Small Low)as(Fit & owns & Rt & O).
exact(conj Fit(ex_intro _ owns(conj(Pres owns Rt)O))).
Qed.

Lemma YheX(s t:S)ev top tail root stack child next bs tx msg fence first:
YaK s ev top tail ->YaK t child next((ev,top)::tail) ->
nested_frames root stack((ev,top)::tail) ->YxP s tail ->
YzL s t ev top ->Yb1 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
Ybic t bs tx msg fence first ev next ->Yxz t ev msg bs ->
Yok bs tx msg fence first s ->Yok bs tx msg fence first t.
Proof.
intros Cs(At & Bt & Ct)N Full(Hi & Keep & _ & Slots)Pres Msg Ready Loc Old rec p(e & r & fs & (A & B & Ch) & Edge).
rewrite At in A;injection A as <-;rewrite Bt in B;injection B as <-.
pose proof(Ylb t child next _ Ct _ Ch)as Eq;injection Eq as <-.
destruct Edge as[New|Edge];[injection New as <- <-;exact(conj Ready Loc)|].
destruct(YaJ _ _ _ N)as(((_ & Top & _) & Space & _) & _).
change scratchEnd with 2965299200 in Top.

destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))
as((Links & Out & R) & pm & addr & Slot & Field & Key & Place).
destruct(Yatz root stack ev top tail rec p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(Ylf _ _ _ _ _ N p prev I)as(Gap & Fr).
pose proof Fr as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->Yj t p i=Yj s p i).
{ intros i Small;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+ unfold Ybf,Y8 in Links |- *;unfold Yj in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+ split;[|exact(YeP4 s t ev p prev bs tx msg fence first Hi Fr Gap(Full p prev I)Pres R)].
refine(holds_local _ _ _ _ Out).
intros a[(i & Off & ->)|(i & Off & ->)].
* apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
* destruct Pos as[->|Up];[apply Keep;cbn in Off;lia|].
apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|exact(conj Key Place)]].
destruct Place as[->|High];[now rewrite Msg by now left|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.

Theorem Ylr9(s t:S)ev top tail root stack child next bs tx msg fence first:
YaK s ev top tail ->YaK t child next((ev,top)::tail) ->
nested_frames root stack((ev,top)::tail) ->YxP s tail ->
Ybf s ev msg ->Ycp s ev top ->Yjs s bs tx msg fence first ev ->
YzL s t ev top ->Yb1 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(YfO s tx ->YfO t tx) ->
holds(suspended_output ev next)(memory t) ->Yxz t child msg bs ->
(Yj t next 16=panSem.Word(n2w 2) ->Yj t child 112=Yj t next 40) ->
YBf bs tx msg fence first s ->YBf bs tx msg fence first t.
Proof.
intros C Ct N Full Links Packet Log Up Pres Msg Mark Out Target Tag(Loc & Marks & Saved & Creation).
pose proof Up as(Hi & Keep & _ & Slots).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Obs:YdV s t ev top).
{ intros a([(i & Small & ->)|High] & _);[apply Keep;lia|exact(Hi a High)]. }
refine(conj _(conj(Mark Marks)(conj
(YheX s t ev top tail root stack child next bs tx msg fence first C Ct N Full Up Pres Msg _ _ Saved)
(YdpM s t ev top tail root stack child next C N Ct Obs(Slots 112 ltac:(cbn;tauto))Tag Creation)))).
- intros p E;pose proof(proj1 Ct)as A;unfold YD in E,A;rewrite A in E;injection E as <-;exact Target.
- refine(conj _(conj Out(Yd0K s t ev top bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybf,Y8 in Links |- *;unfold Yj in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj Key Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.
End QaIQ.

Module Q5W.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qma QaIQ QY QZ Qap Qf7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition Yn5(s:S) (ev rec:word 64):Prop:=
forall l,Yj s ev 88=panSem.Word l ->w2n rec<=w2n l /\w2n l+24<=w2n ev.

Lemma YQE(s t:S)ev rec:
YzL s t ev rec ->Yn5 s ev rec ->Yn5 t ev rec.
Proof.
intros(_ & _ & _ & Slots)Log l P;rewrite(Slots 88(or_introl eq_refl))in P;exact(Log l P).
Qed.

Lemma YM9(s:S)ev rec:Ycp s ev rec ->Yn5 s ev rec.
Proof.
intros(tab & k & n & o & cap & size & stride & _ & _ & (A & B & C & D & E) &
(p & data & count & mx & L & _ & _ & Room & _) & Lower & Above & _)l P.
pose proof(Above l P);rewrite L in P;injection P as <-;lia.
Qed.

 
Lemma Yb3L(s t:S)ev rec(sp:word 64):
YG ev ->w2n rec+104<=w2n ev ->w2n sp<=w2n rec ->
Yn5 s ev rec ->
(forall a,w2n sp<=w2n a ->(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->
memory t a=memory s a) ->
YzL s t ev rec.
Proof.
intros(_ & Roof & _)Gap Below Log Keep.
change(w2n ev+280<=2965299200)in Roof.
assert(Low:forall(p:word 64)i,w2n rec<=w2n p ->w2n p+i<w2n ev ->Yj t p i=Yj s p i).
{ intros p i A B;unfold Yj;apply Keep.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros off I E;apply(f_equal(@w2n 64))in E.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia. }
repeat split.
- intros a H;apply Keep;[lia|intros off I;apply Yab3;[exact H|cbn in I;lia]].
- intros i I;apply Low;lia.
- intros l P i I;destruct(Log l P);apply Low;lia.
- intros i I;unfold Yj;apply Keep.
+ rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+ intros off J Eq;apply(f_equal(@w2n 64))in Eq;cbn in I,J.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Q5W.

Module Qc0b.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QaFd QahO Qar1 QajO Qek Qa1 Qca QaK Qdi Qbj QQ Qay QaH QT Qak Qbp Qrd QU Qac Qbu QaM.
Open Scope N_scope.

Import QbRt QG2 QgZ QN QJ Qhj Qv6 QkZ.
Import Qqs Qri Qbu Qb6 QPo QqD Qdn QdG.
Import panLang.
Import panProps.
Import extra.
Import Qdr Qav Qap Qa8 Qbl.
Local Opaque evaluate source_work Yi.
Import Ql4 Qaa QbF Qab QbA Qe7 QbK.
Import QcHs Qj3 QvP Qag QaX QeK Qat Qay Qap QeG QaE.
Definition Yce1:=match snd Yw8 with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition call_data_exp:=match snd Yw8 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example capture_child_scratch:snd Yw8=Dec(strlit "call_data")One call_data_exp(DecCall(strlit "child_mark")One(strlit "scratch_mark")[]Yce1).
Proof. reflexivity. Qed.
End Qc0b.

Module Qc0c.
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
Import Qci QjN QY Q44 Qn9 QU Qqs Qiu Qap Qak Qsy Qc0b QaP QaM Qid QJ Qac Qag Qa8 QN QaX Qj3 Ql4 Qav Qlu QcHs.
Open Scope N_scope.
Lemma YfEz {F}(s t:state 64 F)ev empty keys:
(forall key,List.In key keys ->framed key YDS=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists u last,reached Ybm s(snd Yw8)u /\
evaluate(snd Yw8,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
YAr keys s u /\ Yl t=Yl last /\ globals u=globals s /\Yj u ev 216=panSem.Word(n2w 0) /\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros KeyFrame Code Ev Empty Run.
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in Run;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in *.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Ydl _ _ _ _ _(YlT YDS eq_refl)Next)as(y & Clear & Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaM2 x y ev empty Code Local Ev Empty Clear)as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & last & V & Tail & End2).
destruct(Qid.YPI _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in *.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya7(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YTe(snd Yw8),u)=(Some(panSem.Return(ValWord(n2w 1))),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YTe,u))as[[r|]mid]eqn:Guard.
{ injection Tail as -> ->;discriminate(YcOb _ _ _ Guard). }
destruct(YblD _ _ Guard)as(-> & _).
exists u,last;split;[exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard))|split;[exact Tail|]].
split.
{ intros key Member. change(FLOOKUP(locals(set_var(strlit "msg")(ValWord msg)y))key=FLOOKUP(locals s)key).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(KeyFrame key Member)as(Fk & Kmsg & Kempty). destruct(decide _)as[Bad|];[congruence|].
rewrite(Ybl key YDS Fk x y None Clear Logic.I).
unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
split;[rewrite End,End2;reflexivity|exact(conj G(conj(YfDZ x y ev empty Code Local Ev Empty Clear)Foot))].
Qed.

Theorem YjXB {F}(s t:state 64 F)ev empty keys:
prefix_target child_msg_mark keys(snd Yw8)=Some child_msg_site ->
(forall key,List.In key keys ->framed key YDS=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached Ybm s child_msg_site v /\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last /\YAr keys s v /\globals v=globals s /\
Yj v ev 216=panSem.Word(n2w 0) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya v(strlit "child_mark")sp) /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(YfEz s t ev empty keys Keys C E Empty Run)as(u & z & At & Tail & Slots & Outer & G & Zero & Foot).
destruct(YgP _ _ _ _ Cut _ _ _ _ _ At Tail)as(v & last & Path & Here & Args & Bind).
destruct(YfW _ _ _ _ _ Path)as(w & Prefix & Data).
assert(Cu:code u=Yi)by(rewrite(YlG _ _ _ _ At);exact C).
pose proof(Yf6 _(@YaPm F)_ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z' & Back & Exit).
rewrite Tail in Back;injection Back as <-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|].
split;[unfold Yj;rewrite(f_equal fst Same:memory v=memory u);exact Zero|].
split;[|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
intros sp Sp.
rewrite capture_child_scratch in Path.
destruct(YS3 _ _ _ _ _ _ _ _ Path eq_refl)as(arg & _ & Next).
destruct(YaCW child_msg_mark _ _ _(strlit "child_mark")One(strlit "scratch_mark") []Yce1 eq_refl Next)as(pc & ls & rt & val & mid & (vs & A & L & _) & B & Rest).
injection A as <-.
set(st:=set_var(strlit "call_data")arg u)in *.
assert(Fn:FLOOKUP(code st)(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))
by(unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hs:FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp))
by(unfold st;cbn[set_var set_locals globals];now rewrite G).
destruct(Yar1 _ _ _ _ _ _ _ _ _ Fn Hs L B)as(_ & _ & ->).
assert(Test:spine_keeps(strlit "child_mark")child_msg_mark Yce1=true)by(vm_compute;reflexivity).
unfold Ya;rewrite(YaiX _ _ _ _ _ _ Rest Test);apply Ybt7.
Qed.
End Qc0c.

Module QcaA.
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
Import QRE Qc0c QtN QkI Qqi QY Qkw QRm QU QZ Qsy QO9 QaM QcQ Qat Qri Qbq QoB QkT QJ Qac Qa8 QN Qj3 Qbl QeK QnL Qa7.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.


Definition Ye4l:=strlit "out_start"::strlit "caller"::strlit "to"::YbVU.
Theorem YkYA {F}(s t:state 64 F)ev empty:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached Ybm s Qsy.child_msg_site v /\
evaluate(Qsy.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last /\YAr Ye4l s v /\globals v=globals s /\
Yj v ev 216=panSem.Word(n2w 0) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya v(strlit "child_mark")sp) /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YjXB;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate ||reflexivity.
Qed.

Theorem YdUU {F}(s t:state 64 F)ev rec tail empty:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->Yi9 ev rec tail ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached Ybm s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168 /\Yj site m 160=Yj s ev 176 /\
Yj site ev 216=panSem.Word(n2w 0) /\Ya site(strlit "child_mark")sp /\
YAr[strlit "out_start";strlit "out_size"]s site /\
Yj site ev 32=Yj s ev 32 /\
Yl t=Yl last /\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a /\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(YlW s ->YiL site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YkYA s t ev empty C Ev Empty Run)as(v & last & Here & Bind & Outer & Slots & G & Zero & Mark & Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qsy.child_msg_site,Ybm in Bind,Here;rewrite YapU in Bind,Here.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & p & ls & rt & rv & endc & final & Args & Look & Body & Rest & BindingExit).
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlG _ _ _ _ Here);exact C).

destruct(Av)as(fp & sp & Fp & Sp & Order & Below).
destruct Geo as((Floor & Fit & Al) & Gap & _);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YIp(dec_clock v)vs p ls rt Fn)as(-> & gas & bank & Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(YaTX(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] & Valid & Low & High & A & B).
destruct(YOX(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] & _ & _ & Globals).
assert(Old:forall off,off=168 \/off=176 ->Yj v ev off=Yj s ev off).
{ intros off I;unfold Yj;apply Frame;intros i In Eq;apply Qa7.Ydg in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YUk(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)
Cv Sp Fp Order Typed Body)as(region & Above & End & Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbN _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite <-G;exact Sp|split;[rewrite <-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite <-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
assert(Far:forall i,i<=216 ->memory endc(ev+n2w i)%w=memory v(ev+n2w i)%w).
{ intros i I;change(memory endc(ev+n2w i)%w=memory(set_locals ls(dec_clock v))(ev+n2w i)%w).
apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[change(Yj endc ev 216=panSem.Word(n2w 0));unfold Yj;rewrite Far by lia;exact Zero|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Mark;now rewrite <-G|].
split.
{ intros key[<-|[<-|[]]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Slots;unfold Ye4l,YbVU;cbn;auto 10. }
split.
{ change(Yj endc ev 32=Yj s ev 32);unfold Yj;rewrite Far by lia;apply Frame.
intros i I Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YcnU v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);
unfold Ya;rewrite Slots by(unfold Ye4l;cbn;auto);assumption. }
intro Q;change(YiL endc m);eapply YbEu;[exact Cv|exact(YaxE s v Q(fun k I=>Slots k(or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End QcaA.

Module QaVl.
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
Import alignment.
Import SourceSemantics Parameters.
Import QRE Q5W QaIQ QY Qkw QU Qb8 Qap Qri Qbq QoB QkT QJ Qac QN Qj3 Qaw.
Import QcaA QaM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YbKd(quiet:bool) (s t:S)ev rec:Prop:=
exists site last m fp sp,reached Ybm s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168 /\Yj site m 160=Yj s ev 176 /\
Yl t=Yl last /\YzL s site ev rec /\
(forall a,w2n a<scratchStart ->memory site a=memory s a) /\
(if quiet then YiL site m else True) /\transfer_arguments s site m /\
Yj site ev 216=panSem.Word(n2w 0) /\Ya site(strlit "child_mark")sp /\
YAr[strlit "out_start";strlit "out_size"]s site /\Yj site ev 32=Yj s ev 32.

Lemma Yb7K(quiet:bool) (s t:S)ev rec:
code s=Yi ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yn5 s ev rec ->(if quiet then YlW s else True) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
YbKd quiet s t ev rec.
Proof.
intros C(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Fit & _)Fr Gap
((Ev & _ & (empty & Empty) & _) & (base & cap & top & _ & _ & T & B & _) & _)Log Quiet Run.
rewrite Sp in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fp,sp;auto).
assert(Geo:Yi9 ev rec[])by(refine(conj Fr(conj Gap _));intros f I;inversion I).
destruct(YdUU s t ev rec[]empty C Ev Empty Ar Geo Run)
as(site & last & m & fp' & sp' & R & Launch & Cm & Valid & Sp' & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
assert(Q:if quiet then YiL site m else True)by(destruct quiet;[exact(Qt Quiet)|exact Logic.I]).
exists site,last,m,fp,sp.
refine(conj R(conj Launch(conj Cm(conj Valid(conj Sp(conj Fp(conj Low(conj High(conj B
(conj G(conj Addr(conj Stor(conj Outer(conj _(conj _(conj Q(conj Args(conj Zero(conj Mark(conj Keys Len)))))))))))))))))))).
- apply(Yb3L s site ev rec sp Fr Gap B Log);intros a H Ne;apply Older;auto.
- intros a H;apply Older;left;lia.
Qed.

Definition message_site:=YbKd true.
Definition YaYF:=Yb7K true.
End QaVl.

Module Qbgk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QWp QayT Qalb Qbgj Qatm QUK QH1 Qas QT Qkb Qb8 Qan Qap QCX Qaj Q71 Qkl QQ Qa6 Qgf Qab Qai Qan0 Qao QJ Qac Qag QkZ Qaa QN QG Qy8 QKi Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Quiet.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition YbiD(h:S)f0 ev:Prop:=
forall site x,reached(YdN(Yh f0))h site x ->price_leaf site=true ->
~Yb3U ev bs pl rows n bo arr tx log builder msg fence first site x.

Lemma Ya7H input ctxt s0 k sys h f0 ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->Y7 s ->YG ev ->Yaw s ev rec ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YbiD h f0 ev.
Proof.
intros D start main Sys Hit U P Time Floor Order Kind E Arena Fr Live Root Ix site x At Mark.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yi7 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & <-).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Hit))as Mh.
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(price_route opcode Op)
h x site(proj1 Mh)At Mark)as(mid & Price & Tail).
assert(Entry:YlM h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)
(conj(YIR bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
Live Root)Ix)). }
destruct(Yby0 opcode h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(YdNq input ctxt s0 k sys h mid x(Yi7 opcode)Yhe(Ygx opcode) (Yagz opcode)site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys
Hit U P Time Floor Order
(conj(proj1(proj2(YauH opcode Op)))(ex_intro _ _(Ycoo opcode Op)))Mh Fr Js Orig Price Tail Mark).
Qed.

 
Lemma YbwK h f0 ev:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
forall u a site args x p ls rt val z,
YG ev ->w2n u+104<=w2n ev ->QDj.Yel ev u a ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev u a x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev u a z.
Proof.
intros Kind Safe u a site args x p ls rt val z Fr Gap Cl Here At.
destruct(YgN Yhe _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(q & R & H).
refine(Safe u a q args x p ls rt val z Fr Gap Cl H _).
destruct Kind as[->| ->];exact R.
Qed.
End Quiet.
End Qbgk.

Module QbX7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbOI QaeS Qaf6 QWp QarQ QSD QaeR Qalb QaaU Qbgk QPW QaAU QaZ6 QUK QWK QaAo Qvg QauI Qas QY QT Qkb QXl QGP Qb8 Qap QbV QbQ QaD Qbr QpV QdN Qkl QQ QeV Qab Qao QJ Qac Qag QkZ QN QG Qy8 Qam QKi Qact Qaw Qa7.
Import QKJ Q8M Qgf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YeVi start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
YbiD bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,
Yaw x ev rec ->Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec) ->
Tables s ->Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive)Init Safe Price Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(I0 & Rx)Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN Yhe _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymf in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(YdN(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YbwK s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yi7 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(YaQ3 opcode h x site args Op Mh Visit Here _).
destruct(wmark(Ygx opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(YbkX opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
destruct Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split;[|exact(YpK s x z rec Rx(YPK x z ev rec(proj1(proj2 Wa))Gap High))].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(YdN(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(YZ4 en z val(fun y=>Live ev rec a y /\record_words s y rec)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E D B(Lu & Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh(Lu & Ru);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
exact(YpK s u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp).
exact(conj Ly(YpK s x y rec Rx Kp)).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz(YpK s x z rec Rx Kp)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QbX7.

Module QduI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY QYm QavQ QaIq Qasz QoH Qas QeL QY QT QU Qke Qm7 Qau Qan QZ QTN Qcw QbQ Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ Qa6 QbS Qer Qab Qai QJ QeR Qag Qaa QN QkW QG Qet Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem Yd7W input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YON ext)(Yv6 ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
(Yd9(effect_function YcE 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yah bs tx ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yab h ev ->Yab t ev.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Buf.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YaiL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & _ & Done)|(u1 & l1 & _ & S1 & M1 & B1 & _ & Keep1 & _ & R1 & F1)];[exact(Done Buf)|apply(Yej l1 t ev(f_equal(@Yx _)F1))].
destruct(YaFw _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & _ & Keep2 & A2 & _ & R2 & F2);apply(Yej l2 l1 ev(f_equal(@Yx _)F2)).
destruct(YauC _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & _ & Done)|(u3 & l3 & c & S3 & M3 & B3 & _ & Keep3 & Loc3 & R3 & F3)];[exact(Done(Keep2(Keep1 Buf)))|apply(Yej l3 l2 ev(f_equal(@Yx _)F3))].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
assert(Buf3:Yab u3 ev)by exact(Keep3(Keep2(Keep1 Buf))).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(proj2(Yr8 chg u3 l3 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Lf)). }
pose proof(proj2(Yr8 chg u3 u4 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "c")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yv6 ext)=Some([(strlit "addr",One)],(Yz7 ext,YON ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(Yv6 ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yhw(Yv6 ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yej last l3 ev(f_equal(@Yx _)Ft)).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(Yz7 ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(BufZ:Yik z ev rec).
{ assert(BufE:Yab en ev)by exact(Keep5 Buf4).
destruct ext.
- destruct(Ya2A input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(_ & Keep & _ & _ & _ & _ & (S & _) & _).
exact(conj S(Keep BufE)).
- assert(Key:YdQ en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|apply(Yio en z ev)].
+ exact(Ysn en z _(proj1 M5)Body _(or_intror(or_intror(or_intror eq_refl)))).
+ intros i I;unfold Yj;unfold Ymm in I.
pose proof(YaJ _ _ _ N)as((_ & Gap & _) & _).
refine(Y1a input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In) (proj1(proj2(proj1(proj2(proj2 Ben)))))_ Kp Kaddr Spen _ _ U P Body _).
all:try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
all:lia.
+ exact BufE. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(proj2(Yr8 T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr BufZ Tail Lf)).
Qed.
End QduI.

Module QbpB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QduI QavQ QnJ QbJW QaVi QT QVG Qan QaK QbQ Qaj Qp1 QdN QQ Qa6 QbS Qbp Qgf Qab Qai QJ QaW Qac Qaa QN QEZ QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.

Theorem YbBD input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yab s ev ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
(rj_inv s ev rec tail l bs tx msg fence first t /\Yab t ev) /\
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Buf Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op Yz4)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
split.
2:{ exact(YflQ input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call). }
refine(Yc9F main sys s t root stack ev rec tail l op bs tx msg fence first Byte At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
assert(Bh:Yab h ev)by(change(Yab(Yl h)ev);rewrite Eq;exact Buf).
assert(Ty:lower<=clock y).
{ pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(Yab4 input ctxt s0 k _ YCA YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yab4 input ctxt s0 k _ hash_tail YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yab4 input ctxt s0 k _ size_tail YBq true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split;[exact Jy|].
destruct Kind as[->|[->| ->]].
- exact(Yd7W input ctxt s0 k _ YCA YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Bh).
- exact(Yd7W input ctxt s0 k _ hash_tail YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Bh).
- exact(Yd7W input ctxt s0 k _ size_tail YBq true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Bh).
Qed.
End QbpB.

Module QduJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qkh QaIq QcG6 QT QU Qan QZ QaD Qa6 QbS Qai Qcf QJ QaW QN QG Qaz Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Theorem Ylda input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Y7 en ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Ya0 z ev rec /\YeG en z bs tx msg fence first.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After.
pose proof B as(N & _ & _ & (R & Cache & Idx) & _).
destruct(YaJ _ _ _ N)as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

split.
- destruct(YbEk input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa & ak & _ & _ & (Stack & _) & _);exact Stack.
- pose proof(YaN _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(Yer3 input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After(proj1(proj1(proj1(proj2 B))))R Cache Idx Order Key Hi Fit Run).
Qed.
End QduJ.

Module QcHt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qkh Qaa3 Qctq QavQ QaGY QaVi QduJ Qctp QCE QT QVG Qan Qp7 QaK Qaj QaD Qp1 QdN QQ Qa6 QbS Qbp Qgf Qv3 Qab Qai QJ QaW Qaa QN QEZ QG Qaz Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.

Lemma YkCh {F}(s x y:state 64 F)bs tx msg fence first:
YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
YeG s x bs tx msg fence first ->YeG s y bs tx msg fence first.
Proof.
intros[Eq|(_ & D & B & K & _)]W H;[exact(Yt6 s x y _ _ _ _ _ Eq H)|].
refine(YpL s x y _ _ _ _ _ H _).
intros owns R;exists owns;split;[|auto].
pose proof R as(hp & _ & _ & _ & P & A & Max & _).
refine(YsX x y bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold Yo;rewrite K by(apply in_or_app;left;cbn;tauto);exact P|exact A|exact(conj(N.le_refl _)Max)|
apply K;apply in_or_app;left;cbn;tauto|apply K;apply in_or_app;left;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.

Theorem Yd7g input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
YeG s t bs tx msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op Yz4)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(proj1(proj2(Y6d(fun y=>YeG s y bs tx msg fence first)
(fun x y=>YkCh s x y bs tx msg fence first)main sys s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(YcK s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(Yab4 input ctxt s0 k _ YCA YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yab4 input ctxt s0 k _ hash_tail YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yab4 input ctxt s0 k _ size_tail YBq true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split.
2:{ split;[|exact(proj1 Ly)].
assert(Zero:YeG s s bs tx msg fence first)by(intros owns R0;exists owns;auto).
refine(YpL s h y _ _ _ _ _(Yt6 s s h _ _ _ _ _ Eq Zero)_).
destruct Kind as[->|[->| ->]].
- exact(Yd72 input ctxt s0 k _ YCA YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)).
- exact(Yd72 input ctxt s0 k _ hash_tail YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)).
- refine(Yd72 input ctxt s0 k _ size_tail YBq true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty _).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Pre.
destruct(Ylda input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak'
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After)as(Stz & W).
exact(conj Stz(YpL h en z _ _ _ _ _ Pre W)). }
destruct Kind as[->|[->| ->]].
- exact(YaSX input ctxt s0 k _ YCA YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_balance_shape(proj1 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- exact(YaSX input ctxt s0 k _ hash_tail YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- refine(YaSX input ctxt s0 k _ size_tail YBq true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YdXI input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End QcHt.

Module Qa26.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qd6 Qbe Qaqy QY QeO Qel Qb8 QsG QaK QZ Qap QV7 Qak QaV Q7J Q2A Qsg QhE Qbr QQ Qbp Qer QdS Qab QaH QJ Qbv Qag QN Qauj Qay QhH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Definition Y18 {F}(x:state 64 F)ev rec a v:=
YZn x ev rec /\memory x a=v.
Lemma YbPg {F}(x y:state 64 F)ev rec a v:
Yx y=Yx x ->Y18 x ev rec a v ->Y18 y ev rec a v.
Proof.
intros Eq(W & Old);split;[exact(Yei x y ev rec Eq W)|now rewrite(f_equal fst Eq:memory y=memory x)].
Qed.

Theorem YkY7 {F} conditional(s t:state 64 F)ev rec a v r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->a<>(ev+n2w 0)%w ->
Y18 s ev rec a v ->evaluate(jump_body conditional,s)=(r,t) ->YaU r ->Y18 t ev rec a v.
Proof.
intros M Fr Gap Cls Out Live Run Flow.
set(P:=fun x:state 64 F=>Y18 x ev rec a v).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(YbPg x y ev rec a v Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:YdX(jump_body conditional)s P(jump_body conditional)).
{ refine(YaHn(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W & Old);pose proof W as((Ev & _) & _).
assert(A:eval x(Yfl(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(Ydy x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(YbyH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YKr _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
pose proof(YdiY x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy & _).
assert(Fields:forall i,8<=i<=232 ->Yj y ev i=Yj x ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[exact Wy|].
rewrite(YfbG x y _ _ _ res A Width E a Out);exact Old.
+ intros x res y At L E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct L as(W & Keep).
split;[exact(YXv q x y ev rec 2 res Old Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Good)|].
exact(eq_trans(Yb98 q x y ev rec 2 res Old Mx Fr Gap W E Good a Cls)Keep).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(YbP 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(YbPg x z ev rec a v Eq L).
+ exact(Yoq(jump_body conditional)s P T YcE(YahD(jump_body conditional)s ev rec a v M Fr Gap Cls)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

 
Theorem Ye4k {F} conditional(s t:state 64 F)ev rec a:
eval s Yan=Some(ValWord(n2w(YED conditional))) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->saved_observation ev rec a ->a<>(ev+n2w 0)%w ->Yen ev rec a ->
Y18 s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Out Hand Live Call.
set(en:=YaY s(n2w(YED conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Y18 z ev rec a(memory s a)).
{ intros z r Run Good;destruct(Yb10 conditional)as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>Y18 x ev rec a(memory s a))r Route Look eq_refl M
(fun x y=>YbPg x y ev rec a(memory s a)));[|exact Run|exact Good].
intros u o Body Flow;apply(YkY7 conditional(set_locals FEMPTY(dec_clock en))u ev rec a(memory s a)o M Fr Gap Cls Out Live Body);
destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w(YED conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Az);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
End Qa26.

Module Qa5A.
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
Import Qd6 Qa26 Qaqy QI4 QuB QHj QeL QT QgZ QeO Qel QsG QaK Qap Qaj QaV Qsg Qbr QQ Qbp Qer Qab QaH QCW QJ Qbv Qag QiU QN Q6P QG Qay Que QhH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YdUL {F} stmt(s t:state 64 F)ev rec fuel r a v:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
saved_observation ev rec a ->Y18 s ev rec a v ->evaluate(stmt,s)=(r,t) ->YaU r ->Y18 t ev rec a v.
Proof.
intros Check M Fr Gap Watch(Live & Old)Run Flow.
split;[exact(YXv stmt s t ev rec fuel r Check M Fr(proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Run Flow)|].
exact(eq_trans(Yb98 stmt s t ev rec fuel r Check M Fr Gap Live Run Flow a Watch)Old).
Qed.
Lemma Ye4f input ctxt s0 k ev rec a v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YG ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->scratchStart<=w2n a ->
YdX QG.entry_call start(fun x=>Y18 x ev rec a v)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>Y18 x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y)by(intros x y E;exact(YbPg x y ev rec a v E)).
assert(Ord:forall p,Yd9(effect_function YcE 2)p=true ->YdX QG.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(YdUL p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W & Old).
split;[exact(proj1(Y4n x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|].
- rewrite K by exact Sa;exact Old. }
apply YaC6;[exact Same| |].
- apply(YahD _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YadS.
+ apply Ord;vm_compute;reflexivity.
+ refine(Ychs input ctxt s0 k P D Same Scr _).
intros u z r Mu Seen Push Good;exact(YdUL Yacl u z ev rec 2 r a v ltac:(vm_compute;reflexivity)Mu Fr Gap Cls Seen Push ltac:(destruct r;exact Good ||contradiction)).
Qed.

 
Theorem YdUJ input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64)f body a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
YdX QG.entry_call start(fun x=>Y18 x ev rec a(memory s a))body ->
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord op) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yen ev rec a ->Y18 s ev rec a(memory s a) ->
evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=YaY s op).
pose proof(Yis _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Y18 z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(YEN _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(YwS _ _ Fn)as Lookup.
destruct(YkK _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YaaS en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(Yx6 en z _ _ _(fun x=>Y18 x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>YbPg x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow ||contradiction. }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Az);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
End Qa5A.

Module QaBZ.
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
Import Qd6 Qa5A Qa26 Qaqy QeL QY QT Qel QaK QZ Qap QbQ QhE Qbr QQ Qaf5 QoI QMz Qbp Qer QdS Q7I QjM QjI Qao QJ Qbv QN QG Qaw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.


 
Definition saved_slot(ev rec a:word 64):=w2n rec<=w2n a /\ w2n a+8<=w2n rec+104 /\
exists i,i<=96 /\ a=(rec+n2w i)%w.

Lemma YIO {F}(x:state 64 F)ev rec a v:
saved_slot ev rec a ->Y18 x ev rec a v ->cellP x ev rec a v.
Proof.
intros(L & H & _)(W & Old);split;[exact W|split;[|exact Old]].
destruct(proj1(proj2 W))as(b & c & top & B & C & _ & _ & Side).
intros b' c' B' C';rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;lia.
Qed.
Lemma Ybkt {F} stmt(s:state 64 F)ev rec a v:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->
forall site f args,YcE f=true ->YJ site f args ->
YcC stmt s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros M Fr Gap Slot site f args Check Here x p ls rt o z Visit(Words & _ & Old)Enter Run Good.
apply(YIO z ev rec a v Slot).
exact(YahD stmt s ev rec a v M Fr Gap(or_introl(proj2(proj2 Slot)))site f args Check Here
x p ls rt o z Visit(conj Words Old)Enter Run Good).
Qed.
Lemma YbPe {F}stmt(s t:state 64 F)ev rec fuel r a v:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
saved_slot ev rec a ->cellP s ev rec a v ->evaluate(stmt,s)=(r,t) ->YaU r ->cellP t ev rec a v.
Proof.
intros Check M Fr Gap Slot(W & _ & Old)Run Flow.
apply(YIO t ev rec a v Slot).
exact(YdUL stmt s t ev rec fuel r a v Check M Fr Gap(or_introl(proj2(proj2 Slot))) (conj W Old)Run Flow).
Qed.

Lemma YkZi {F}(e y:state 64 F)ev rec a v o:
mapped e ->YG ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yab e ev ->Y7 e ->cellP e ev rec a v ->
evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaU o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena Live Run Flow.
refine(YcYh e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live Run Flow).
- intros root site Here;exact(Ybkt root e ev rec a v M Fr Gap Cls site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W & Ba & Old)Bx Ax En Ru Fl.
destruct(YbDU x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(Ya6j x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
assert(N64:a<>(ev+n2w 64)%w)by(intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_ & Hi & _);lia).
assert(N184:a<>(ev+n2w 184)%w)by(intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_ & Hi & _);lia).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
+ intros b0 c0 B0 C0;rewrite(YaF9 x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YaF9 x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
+ rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
- intros x o' z Mx L E Fl;exact(YbPe Yakh x z ev rec 8 o' a v ltac:(vm_compute;reflexivity)Mx Fr Gap Cls L E Fl).
Qed.
Theorem Ye4m {F}(s t:state 64 F)ev rec a:
eval s Yan=Some(ValWord(n2w 81)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
saved_slot ev rec a ->Yen ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yab s ev ->Y7 s ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Call.
destruct YcYi as(Route & Fn).
apply(Yctt s t ev rec(n2w 81)_ _ a Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(YkZi(set_locals FEMPTY(dec_clock(YaY s(n2w 81))))y ev rec a(memory s a)o M Fr Gap Cls Ra N32 N40 Buf Arena Live Body Flow).
Qed.
Lemma YkZm {F}(start e y:state 64 F)(rev:bool)ev rec a v o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
(forall i,List.In i YO9 ->Ylg(w2n ev+i)8 a) ->
Yab e ev ->Y7 e ->cellP e ev rec a v ->
evaluate(output_body rev,e)=(o,y) ->YaU o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Run Flow.
refine(Yc0n start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Ybkt _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(YoQ u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z K Px;exact(Ygwr x z ev rec a v Fr Gap Out K Px).
Qed.
Theorem Ye4n input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w(YJ0 rev))) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->Yen ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->(forall i,List.In i YO9 ->Ylg(w2n ev+i)8 a) ->
Yab s ev ->Y7 s ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Out Buf Arena Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YbKH input ctxt s0 k s t ev rec(n2w(YJ0 rev))(Ybvs rev)(output_body rev)a D(output_nullary rev)(output_code rev));
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(YkZm start _ y rev ev rec a(memory s a)o Cs Inside M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Body Flow).
Qed.
End QaBZ.

Module QbOM.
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
Import Qi7 Qwh Qd6 QjY QcGX Qa1V QbGG QLW QaBZ QaVi QJt Qas QeL QT QU Qke Qm7 QeO Qel QVG Qan QaK QZ Qcw Qaj Qm4 Qhk QaV QhE Qbr Qp1 QdN Qeg QQ QbZ Qa6 QbS Qbp Qer Qgf Qab Qai QaH QJ QaW QeR QfY Qac Qag QiU Qaa QN QkW QEZ QG Qay Qaz QhH Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.




Theorem YcAh(ext:bool)input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b x val0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
Yd9(effect_function YcE 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
(ext=true ->Yah bs tx) ->
reached QG.entry_call start fb h ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
saved_slot ev rec x ->YKO ev x ->w2n rec<=w2n x ->scratchStart<=w2n rec ->cellP h ev rec x val0 ->cellP t ev rec x val0.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low Cls Unt Rx Lo Mh.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Ycf1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & _) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (K1 & _) & _ & _ & R1 & F1)].
{ exact(YaIN h t ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l1 t ev rec x val0(f_equal(@Yx _)F1)).
pose proof(YaIN h u1 ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 B1))))K1)as G1.
destruct(YebK _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & _) & _ & A2 & _ & R2 & F2).
apply(cellP_data l2 l1 ev rec x val0(f_equal(@Yx _)F2)).
pose proof(YaIN u1 u2 ev rec x val0 Fr Unt G1(proj1(proj1(proj1(proj2 B2))))K2)as G2.
destruct(YebH _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & _) & _)|(u3 & l3 & c & S3 & M3 & B3 & (K3 & _) & _ & Loc3 & R3 & F3)].
{ exact(YaIN u2 l2 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l3 l2 ev rec x val0(f_equal(@Yx _)F3)).
pose proof(YaIN u2 u3 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 B3))))K3)as G3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(YbPe chg u3 l3 ev rec 2 _ x val0 Cc M3 Fr Gap Cls G3 E Lf). }
pose proof(YbPe chg u3 u4 ev rec 2 None x val0 Cc M3 Fr Gap Cls G3 E Logic.I)as G4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
destruct(Ycf2 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(YebM u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor & Top & _);change scratchEnd with 2965299200 in Top.
assert(G5:cellP u5 ev rec x val0).
{ apply(YMg u4 u5 ev rec x val0 Fr Gap Rx G4(proj1(proj1 I5))).
intros a0 A0;apply Warm;change(w2n Yy)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(YdiK u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YE bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yx _)Ft)).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yak7 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YiI u5 en _ _ eq_refl Cache5)(YdD u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(YMg en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(YaVi input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YiI u5 en _ _ eq_refl Cache5)(YdD u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body a0 A0). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(YbPe T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
- destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yx _)Ft)).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:YdQ en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(YMg en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(Y1a input ctxt s0 k en z v a0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)(Ycd u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(YbPe T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
Qed.
Theorem Yg0A input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
saved_slot ev rec addr ->Yen ev rec addr ->YKO ev addr ->w2n rec<=w2n addr ->
cellP s ev rec addr(memory s addr) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
memory t addr=memory s addr.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Cls Hand Unt Rx Live Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op Yz4)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(en:=YaY s(n2w op)).
pose proof(Yis _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(Ytm op))h ->
Yl h=Yl s ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
cellP y ev rec addr(memory s addr)).
{ intros h y r Site Eq Run Good.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H.
assert(Ty:lower<=clock y)by exact(N.le_trans _ _ _ Time H).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Visit.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yx _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
- destruct YxT as(Cc & Ka & Kc).
exact(YcAh false input ctxt s0 k _ YjM YCA h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct YxT as(Cc & Ka & Kc).
exact(YcAh false input ctxt s0 k _ YjM QjY.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct(proj2 size_checks)as(Cc & Ka & Kc).
exact(YcAh true input ctxt s0 k _ YBq size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
}
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec addr(memory s addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main sys en z op _ _ ret(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yx _)Fin)(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main sys en z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yx _)Fin)(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(YP _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End QbOM.

Module Q8N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcar QbpB Qkh QcHt QLW Qpx QctI Qb9 QbOM Qave QaBZ QanK Qvg Qas Qcj QY QT Qel Qb8 Qan QcK QaK QZ Qap QaE QuH QaD Qpb QhE Qp1 Qbp Qai QJ Qh5 Qaa QN QG Qk5 Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Local Opaque dispatcher.


Lemma Y0f(s t:S)bs tx msg fence first:
YeG s t bs tx msg fence first ->Yb1 s t bs tx msg fence first.
Proof.
intros Keep owns R;destruct(Keep owns R)as(more & T & Add).
exact(Yd4 t bs tx msg fence first more owns Add T).
Qed.

 
Lemma YTN(s t:S)ev msg:
Ybf s ev msg ->Ybf t ev msg ->
(forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i) ->
forall i,i=152 \/i=160 ->Yj t msg i=Yj s msg i.
Proof.
intros(A & B)(C & D)Keep i E.
rewrite !Ybo;destruct E as[->| ->];
[rewrite <-C,<-A;rewrite <- !Ybo;exact(Keep 168(or_introl eq_refl))|
rewrite <-D,<-B;rewrite <- !Ybo;exact(Keep 176(or_intror eq_refl))].
Qed.

Lemma Ya87(s:S)ev rec i:
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
(i=168 \/i=176) ->let a:=(ev+n2w i)%w in
Yls ev rec a /\Yen ev rec a /\YKO ev a /\
w2n rec<=w2n a /\cellP s ev rec a(memory s a).
Proof.
intros(_ & Roof & _)Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_ & _ & _ & base & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _) & _).
intros b c Hb Hc;rewrite B in Hb;injection Hb as <-;rewrite C in Hc;injection Hc as <-;right;lia.
Qed.

Theorem YkYd input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
Yok bs tx msg fence first s ->Yok bs tx msg fence first t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
(ws & item & items & _ & _ & _ & _ & _ & _ & Rows)Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YbBD input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _ & et & rt & atab & ktab & _ & _ & _ & Stt & _ & _ & Links).
pose proof(proj1(proj1 Xt))as(Et & _);pose proof(proj1 Stt)as Epost.
unfold YD in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(Yayh s t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1(proj1 Xt))Obs _ _ _ Saved).
- apply Y0f.
exact(Yd7g input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items
D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
- intros i I;destruct I as[<-|I].
+ exact(proj1(proj2(Yd7f input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call))).
+ refine(YTN s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j Choice;destruct(Ya87 s ev rec j Fr Gap Live Choice)as(Cls & Hand & Unt & Rx & Cell).
exact(YbTf input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- intros i Choice;destruct(Yzf ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
exact(Yg0A input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak a
D Kind Root Site U P Time Floor Order N Lo J Ix L Slot Hand Unt ltac:(lia) (YIO s ev rec a _ Slot(conj Live eq_refl))Fetch Call).
Qed.
End Q8N.

Module QaMZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkh QbpA QaeS Qpx QblF Qbgj QaIP QUK Qvg Q8y QdA Qas QY QT Qb8 Qan QaK Qa1 Qap QaE Qgx Qaj QuH QaD Qpb Qbr QQ QbS Qbp Qab Qai QJ Qac QkZ Qaa QN QG Qaz Qaw Qa7.
Import Q8M Qkl QbX7 Qbgk QWp Qa9G Q8N Qeu Quw Qcc QpG Qf7.
Import Qad QaIQ QKJ QaEf Qart Qma QeJ QqM QZ Qao.
Import Qb9 Qaf6 QGm QaL Qvk Qia Qjp Qbh Qcj Qcf.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.



Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Y6D(s pre:S)ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yo s hp ->w2n hp<=scratchStart ->
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
YoX s pre ev ->record_words s pre rec ->
Yj pre ev 112=Yj s ev 112 ->
YzL s pre ev rec.
Proof.
intros Nest X Hp Hi Ok High Keep Slot.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Packet:forall a,YdW s ev a ->scratchStart<=w2n a ->memory pre a=memory s a).
{ intros a Own Floor.
destruct(Y4g s root stack ev rec tail l hp a Nest X Hp Hi Own Floor)as(Cls & _ & Cell).
destruct(YDs s root stack ev rec tail l hp Nest X Hp Hi a Own Floor)as(_ & Hand & _).
exact(proj2(proj2(proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)))). }
pose proof(proj1(proj1(proj2 X)))as(tab & k & n' & ord & cap & size & stride & Tab & _ & _ &
(p & data & count & mx & L & _ & Low & Room & _) & _).
pose proof Fr as(Floor & Roof & _).
change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Floor.
refine(conj High(conj Keep(conj _ _))).
- intros q P i I;rewrite L in P;injection P as <-;apply Packet.
+ right;exists p;split;[exact L|exists i;split;[cbn;lia|reflexivity]].
+ rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|I]].
+ apply Packet;[left;exists tab;split;[exact Tab|now left]|].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ exact Slot.
+ destruct(Ya87 s ev rec i Fr Gap(proj1 X)ltac:(cbn in I;lia))as(K & Hand & Unt & Lev & Cell).
assert(Ne:forall j,j=32 \/j=40 ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j Off Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
exact(proj2(proj2(proj2(proj1 Ok rec _ Fr Gap
(conj K(conj Unt(conj Lev(conj(Ne 32(or_introl eq_refl))(Ne 40(or_intror eq_refl))))))Hand Cell)))).
Qed.

Lemma YbaM(s x t:S)ev rec:
YzL s x ev rec ->YzL x t ev rec ->YzL s t ev rec.
Proof.
intros(H & R & L & S0)(H' & R' & L' & S1).
refine(conj(fun a A=>eq_trans(H' a A)(H a A))(conj(YpK s x t rec R R')
(conj _(fun i I=>eq_trans(S1 i I)(S0 i I))))).
intros p P i I.
exact(eq_trans(L' p(eq_trans(S0 88(or_introl eq_refl))P)i I) (L p P i I)).
Qed.

 
Definition YbRh(pre t:S)bs tx msg fence first:Prop:=
exists ev rec tail child next,
YaK pre ev rec tail /\YaK t child next((ev,rec)::tail) /\
YzL pre t ev rec /\Yb1 pre t bs tx msg fence first /\
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj pre msg i) /\
YfO t tx /\holds(suspended_output ev next)(memory t) /\
Yxz t child msg bs /\
(Yj t next 16=panSem.Word(n2w 2) ->Yj t child 112=Yj t next 40).

Lemma Ye7c(s pre t:S)ev rec tail root stack bs tx msg fence first:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YxP s tail ->Ybf s ev msg ->Ycp s ev rec ->
Yjs s bs tx msg fence first ev ->
Ya0 pre ev rec ->YzL s pre ev rec ->
YeG s pre bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i) ->
YBf bs tx msg fence first s ->
YbRh pre t bs tx msg fence first ->YBf bs tx msg fence first t.
Proof.
intros C N Full Links Packet Log(A & B & _)Up Pres Msg Old
(p & r & fs & child & next & (A' & B' & Ch) & Ct & Up' & Pres' & Msg' & Marks & Out & Target & Tag).
unfold YD in A;rewrite A in A';injection A' as <-;rewrite B in B';injection B' as <-.
assert(Sp:spill_chain pre ev rec((ev,rec)::tail)).
{ refine(Yo4 s pre ev rec _ _(proj2(proj2 C)) (proj1(Ypi _ _ _ _ _ N))_).
intros a([(i & Small & ->)|Hi] & _).
- apply(proj1(proj2 Up));lia.
- exact(proj1 Up a Hi). }
pose proof(Ylb _ ev rec _ Sp _ Ch)as Eq;injection Eq as <-.
exact(Ylr9 s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Links Packet Log
(YbaM s pre t ev rec Up Up')
(YeA s pre t _ _ _ _ _(Y0f _ _ _ _ _ _ _ Pres)Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I)) (fun _=>Marks)Out Target Tag Old).
Qed.
End QaMZ.

Module QaYT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QY Qap QZ QbA QcK QaL QIK QaM QN QT.
Open Scope N_scope.

Definition Y8o {F}(s:state 64 F)ev:Prop:=
exists off size,Ya s(strlit "out_start")off /\Ya s(strlit "out_size")size /\
(size=n2w 0 \/w2n off+w2n size<=w2n(Y8(memory s)ev 32)).

Lemma YgwK {F}(s site ready entry:state 64 F)ev cr sp:
YG ev ->w2n sp<=w2n ev ->
Yj site ev 216=panSem.Word(n2w 0) ->Ya site(strlit "child_mark")sp ->
YAr[strlit "out_start";strlit "out_size"]s site ->
Yj site ev 32=Yj s ev 32 ->
YAr[strlit "child_mark";strlit "out_start";strlit "out_size"]site ready ->
(forall m,Ya ready(strlit "child_mark")m ->Yj entry cr 48=panSem.Word m) ->
(forall m,Ya ready(strlit "out_start")m ->Yj entry cr 72=panSem.Word m) ->
(forall m,Ya ready(strlit "out_size")m ->Yj entry cr 80=panSem.Word m) ->
(forall a,w2n ev<=w2n a ->memory entry a=memory site a) ->
Y8o s ev ->holds(suspended_output ev cr)(memory entry).
Proof.
intros(_ & Roof & _)Le Zero Mark Keys Len Slots Child Off Size High(a & b & A & B & Bound).
change(w2n ev+280<=2965299200)in Roof.
assert(At:Yj entry cr 48=panSem.Word sp).
{ apply Child;unfold Ya;rewrite Slots by(cbn;auto);exact Mark. }
assert(O:Yj entry cr 72=panSem.Word a).
{ apply Off;unfold Ya;rewrite Slots,Keys by(cbn;auto);exact A. }
assert(Z:Yj entry cr 80=panSem.Word b).
{ apply Size;unfold Ya;rewrite Slots,Keys by(cbn;auto);exact B. }
assert(H:forall i,i<=216 ->Yj entry ev i=Yj site ev i).
{ intros i I;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(eq_trans(H 216 ltac:(lia))Zero)|].
rewrite(Ybo entry cr 48)in At;injection At as Eq.
rewrite(Ybo entry cr 72)in O;injection O as EqO.
rewrite(Ybo entry cr 80)in Z;injection Z as EqZ.
pose proof(eq_trans(H 32 ltac:(lia))Len)as Same.
rewrite !Ybo in Same;injection Same as EqL.
rewrite Eq,EqO,EqZ,EqL;auto.
Qed.
End QaYT.

Module QbjP.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qdr Qks Qwn QY Qgg QT QU Quv Qap Qak Qa0 QaM QQ MessageFields Qri QxT Qaf QBe QJ Qac Qag Qmh QN QaX Ql4 Qav QcE.
Open Scope N_scope.

Lemma YjXU {F} root(start s t:state 64 F)m ret :
code s=Yi ->Ya s(strlit "cm")m ->reached root start launch_tail s ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists entry pushed value,reached root start(Yh guestFn_start_child)entry /\
evaluate(Yh guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\
Yl t=Yl pushed /\Yl entry=Yl s /\Ya entry(strlit "cm")m /\Ya entry(strlit "kind")(n2w 1) /\
YiE entry Yfw /\YAr[strlit "child_mark";strlit "out_start";strlit "out_size"]s entry.
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in E.
destruct(Yp5 _ _ _ _ _ _ E)as(vs & p & ls & rt & rv & z & A & L & Body & Exit).
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;injection Exit as _ <-.
assert(Tick:clock s<>0).
{ destruct(Ydl _ _ _ _ _(YlT(discard "start_child" launch_args)eq_refl)E)as(mid & Call & _).
intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:QJ.entry_call s(strlit "start_child")launch_args p ls rt)by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(YaEr s vs p ls rt C L)as Keys.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdaA,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
injection A as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros key[<-|[<-|[<-|[]]]];symmetry;assumption.
Qed.

Local Opaque evaluate.
Theorem YjX5 {F} root(start s t:state 64 F)msg ret:
reached root start(Yh guestFn_start_child)s ->Ya s(strlit "cm")msg ->
Ya s(strlit "kind")(n2w 1) ->YiE s Yfw ->
evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start YfJ u /\evaluate(YfJ,u)=(Some(panSem.Return ret),last) /\
Yx u=Yx s /\Yx t=Yx last /\
Ya u(strlit "cm")msg /\Ya u(strlit "kind")(n2w 1) /\YiE u(strlit "csnap"::Yfw) /\YAr[strlit "child_mark";strlit "out_start";strlit "out_size"]s u.
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & [= <-] & Body & ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in *.
assert(Mu:Ya u(strlit "cm")msg /\Ya u(strlit "kind")(n2w 1))
by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(YfX,u)=(None,u)).
{ rewrite evaluate_eqn;cbn[YfX Yh guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(Ydl YfX _ u last ret(fun a b x Bad=>Yih YfX eq_refl a b _ Bad)Body)
as(z & First & Guard);rewrite P in First;injection First as <-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(YaQC g q _ _ _ eq_refl Guard)as Pass end.
destruct(YK6 _ _ _ _ _ _ _ Guard)as(_ & Tail).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists u,last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
split.
2:{ intros key[<-|[<-|[<-|[]]]];unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
intros key[<-|In].
+ exists(n2w 0);unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(Scalars key In)as(w & Val);exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn[Yfw List.map List.In]in In;intuition discriminate|exact Val].
Qed.

Theorem Ya6T {F} root(start s t:state 64 F)m ret:
code start=Yi ->Ya s(strlit "cm")m ->reached root start Qri.launch_tail s ->
evaluate(Qri.launch_tail,s)=(Some(panSem.Return ret),t) ->
exists en opened frame ready endcall rv,reached root start(Yh guestFn_frame_open)en /\Ya en(strlit "msg")m /\Ya en(strlit "kind")(n2w 1) /\Yx en=Yx s /\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start Ymh ready /\Yl ready=Yl opened /\YiE ready(strlit "csnap"::Yfw) /\
evaluate(Ymh,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall /\YAr[strlit "child_mark";strlit "out_start";strlit "out_size"]s ready.
Proof.
intros C0 Cm0 Site Exec;pose proof(YN _ _ C0 _ _ Site)as C;destruct(YjXU root start s t m ret C Cm0 Site Exec)as(st & pushed & rv & Reach & Child & End & EntryFrame & Mc & Kind & Keys & Slots).
destruct(YjX5 root start st pushed m rv Reach Mc Kind Keys Child)as(caller & endcall & At & Run & Data & Exit & Cm & K & Scalars & Kept).
assert(Cc:code caller=Yi)by(exact(YN _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" Y1y)Ymh,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y1y)Ymh)caller)in At.
destruct(Yp5 _ _ _ _ _ _ Run)as(vs & p & ls & sh & value & opened & Args & Look & Call & Rest).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y1y p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y1y extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Cc,YavO in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in * end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in * end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(Yx caller=Yx s);exact(eq_trans Data(f_equal(@Yx _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|split;[exact(eq_trans(f_equal(@Yx _)End)Exit)|]]]]].
intros key I;change(FLOOKUP(locals caller)key=FLOOKUP(locals s)key);rewrite Kept,Slots by exact I;reflexivity.
Qed.

Local Opaque evaluate Yi.

 
Theorem resume_output_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:Yaoz R fs_ok)(s t:state 64 F)rec ret:
R Ymh s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiE s(strlit "csnap"::Yfw) ->
evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,R(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "out_start")m ->Yj entry rec 72=panSem.Word m) /\
(forall m,Ya s(strlit "out_size")m ->Yj entry rec 80=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->Yj entry rec k=Yj s rec k) /\(forall a,~YHY rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold Ymh in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold YbjY in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_ && _)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _ <=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) && bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YHX,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YHX ->off<104 /\ exists x,Ya u key x).
{
intros off key In;cbn[YHX List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,Ya _ ?k _ =>destruct(Keys k ltac:(cbn[Yfw List.map List.In];intuition))as(x & X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume YHX)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+ exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl YHX u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|split;[|exact(conj Upper(conj Body End))]]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 72 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 80 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem Ya8B {F} root(start s t:state 64 F)rec ret:
reached root start Ymh s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiE s(strlit "csnap"::Yfw) ->
evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "out_start")m ->Yj entry rec 72=panSem.Word m) /\
(forall m,Ya s(strlit "out_size")m ->Yj entry rec 80=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->Yj entry rec k=Yj s rec k) /\(forall a,~YHY rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof. exact(resume_output_marks_R(reached root start)(YdOZ root start fs_ok)s t rec ret). Qed.
End QbjP.

Module QVc.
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
Import QiP Qah Qov QY QZ QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Example opening_registered:
forallb(fun k=>forallb(entry_ok k YagP)(functions guestAst) &&
keeps_key k YagP(Yh guestFn_frame_open))Yxv=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Ya6M {F}(en opened entry s:state 64 F)frame:
code en=Yi ->
globals en=globals s |+ (strlit "scratch_ptr",ValWord frame) ->
globals entry=globals opened ->
forall v,evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return v),opened) ->
forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key.
Proof.
intros M E G v Body key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C B].
rewrite G,(Yao key _ C(Yh guestFn_frame_open,en)M B _ _ Body);cbn[snd];rewrite E.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QVc.

Module QaG0.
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
Import QaVl QRE Q5W QaIQ QaMZ QY QT Qa2 Qb8 QcK QcW QZ QbF Qap QaE QR8 QsY Qzh QQ QiP QgB QoL Qab QkT QJ Qac Qag QB6 QiX Qj4 QN Qj3 QPe Qaw.
Import Qcc QbS Qjp Qia Qbh.
Import QaYT QbjP QaL QIK.
Import QVc Qov.
Import QaIN QTX QyW Qdd Qah Qbo Qbg Qad.
Import QxG Qko Qj7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Y4I(s t:S)ev rec tail root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YzL s t ev rec ->spill_chain t ev rec((ev,rec)::tail).
Proof.
intros(_ & _ & C)N(Hi & Keep & _).
refine(Yo4 s t ev rec _ _ C(proj1(Ypi _ _ _ _ _ N))_).
intros a([(i & Small & ->)|Above] & _).
- apply Keep;lia.
- exact(Hi a Above).
Qed.

Definition YdY0(quiet:bool) (entry:S) (child cr msg:word 64):Prop:=
if quiet then YiL entry msg
else YcYI entry msg /\YdS(w2n cr)(globals entry) /\
YgE entry child(cr+n2w 103)%w.

Definition Ych4(quiet:bool) (s t:S)ev rec tail root stack:Prop:=
exists entry final child cr msg out,
reached Ybm s(Yh guestFn_frame_start)entry /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yx t=Yx final /\
YD entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
YG child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
w2n child+280<=w2n msg /\w2n msg+176<=w2n rec /\
Yj entry child 112=panSem.Word msg /\YdY0 quiet entry child cr msg /\
transfer_arguments s entry msg /\
Yj entry msg 152=Yj s ev 168 /\Yj entry msg 160=Yj s ev 176 /\
memory entry cr=panSem.Word ev /\Yj entry cr 8=panSem.Word rec /\
Yj entry cr 16=panSem.Word(n2w 1) /\
YaK entry child cr((ev,rec)::tail) /\
nested_frames root(cr::stack)((child,cr)::(ev,rec)::tail) /\
YzL s entry ev rec /\
(Y8o s ev ->holds(suspended_output ev cr)(memory entry)) /\
(forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a).

Theorem YfC0(quiet:bool) (s t:S)ev rec tail root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yn5 s ev rec ->YbKd quiet s t ev rec ->
(if quiet then True else Ya5L s) ->
Ych4 quiet s t ev rec tail root stack.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0((Ev & Old & Emp0 & _) & _)Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len)Rows.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(Ya6T Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(unfold Ybd;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:YpE en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(YP _ _ _ _ Open Me)as Mo.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ya8B Ybm s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y09 en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(YTy en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YD entry child)by(unfold YD;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i & I & ->);rewrite Yq in H by lia;lia. }
pose proof(Ya6M en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:YdY0 quiet entry child cr msg).
{ destruct quiet.
- exact(YalH site entry msg(w2n msg)Room(N.le_refl _)(Yzc site entry Msite Men)HighCell Qt).
- split.
+ apply NNPP;intro Miss.
refine(YgpK s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbD _ _(Ybw _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(YagO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3)Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5)Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(YtZ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YajI en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
assert(Offs:forall j,j=0 \/j=8 \/j=16 ->Yj entry cr j=Yj opened cr j).
{ intros j J;rewrite(Marks j J);unfold Yj;now rewrite(f_equal memory AF:memory ready=memory opened). }
assert(Par:memory entry cr=panSem.Word ev).
{ pose proof(Offs 0(or_introl eq_refl))as Z;unfold Yj in Z;rewrite !(proj1 WORD_ADD_0)in Z;exact(eq_trans Z Parent). }
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Cut _))))))))).
split;[lia|];split;[exact Ptr|];split;[exact Q|];split.
- intros a b A B;rewrite !Fields by lia;exact(Args a b A B).
- rewrite(Fields 152 ltac:(lia)),(Fields 160 ltac:(lia)),(Offs 8 ltac:(auto)),(Offs 16 ltac:(auto)).
assert(Guard:YzL s entry ev rec).
{ refine(YbaM s site entry ev rec Up _).
apply(Yb3L site entry ev rec rec Fr0 Gap0(N.le_refl _) (YQE _ _ _ _ Up Between)).
intros a H _;apply HighCell;lia. }
refine(conj Addr(conj Stor(conj Par(conj OldRec(conj Tag _))))).
split.
+ refine(conj Ev'(conj Cur' _)).
refine(spill_child _ _ _ ev rec(n2w 1)_ _ _ _(Y4I s entry ev rec tail root stack Chain Nest Guard)).
* discriminate.
* refine(conj Par(conj _(conj _(Ybo entry cr 40)))).
-- rewrite Offs by auto;exact OldRec.
-- rewrite Offs by auto;exact Tag.
+ split;[apply allocated_child;assumption ||lia|].
split;[exact Guard|].
split.
* refine(YgwK s site ready entry ev cr sp Fr0 ltac:(lia)Zero Mark Keys Len Slots Saved OffArg Sz _).
intros a H;apply HighCell;lia.
* exact(conj Registered OlderEntry).
Qed.

Definition YaTV:=Ych4 true.
Theorem YaTW(s t:S)ev rec tail root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yn5 s ev rec ->message_site s t ev rec ->
YaTV s t ev rec tail root stack.
Proof.
intros C N M A F G S0 L Site.
exact(YfC0 true s t ev rec tail root stack C N M A F G S0 L Site Logic.I).
Qed.
End QaG0.

Module QaVm.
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
Import QaG0 QRE Q5W QaYT Qbt7 QaIQ QaMZ QY QT Qeq QpG Qia QZ Qap Qcc QaE Qaj QaL QbK QagX QQ Qab QkT QJ Qac Qaa QN QG Qbrn QmS Qjp Qj3 QIK Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma Yb7u input ctxt s0 k(s t:S)child cr msg out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj s child 112=panSem.Word msg ->YiL s msg ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->
YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,YMr child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->Yj t cr i=Yj s cr i) /\
Yj t child 112=Yj s child 112.
Proof.
intros D R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Watch:forall a,YMr child cr a ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
refine(YYN s t child cr a out M Em Ev Cur Fr Gap _
(YeVb input ctxt s0 k D s child cr msg R Ev Cur Fr Lo Gap Ptr Q a(or_intror A))Run).
split;[|exact(proj2 A)];intros i I.
apply YSA;[exact(Y8i child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(Ybzw s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(YYN s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
* intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+ intros en z r Rp Frame Body Flow.
refine(YcpA input ctxt s0 k en child msg _ r z D
(Yn _ _ _ _ _ _ R Rp)_ Fr _ _ _ _ Body Flow).
* change(YD(Yl en)child);now rewrite Frame.
* rewrite Yq by lia;lia.
* left;left;left;rewrite Yq by lia;lia.
* change(Yj(Yl en)child 112=panSem.Word msg);now rewrite Frame.
* change(YiL(Yl en)msg);now rewrite Frame.
- refine(proj2(YYN s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+ split.
* intros i I Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
* intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+ intros en z r Rp Frame Body Flow.
refine(YcpA input ctxt s0 k en child msg _ r z D
(Yn _ _ _ _ _ _ R Rp)_ Fr _ _ _ _ Body Flow).
* change(YD(Yl en)child);now rewrite Frame.
* rewrite Yq by lia;lia.
* right;exists 112;auto.
* change(Yj(Yl en)child 112=panSem.Word msg);now rewrite Frame.
* change(YiL(Yl en)msg);now rewrite Frame. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
Qed.

Definition YaS3(s t:S)ev rec tail:Prop:=
exists child cr msg,
YaK t child cr((ev,rec)::tail) /\
Yj t cr 16=panSem.Word(n2w 1) /\
YzL s t ev rec /\
Yj t child 112=panSem.Word msg /\
transfer_arguments s t msg /\
w2n child+280<=w2n msg /\w2n msg+176<=w2n rec /\
(Y8o s ev ->holds(suspended_output ev cr)(memory t)).

Theorem Ydm2 input ctxt s0 k(s t:S)ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ybm s ->
YG ev ->w2n rec+104<=w2n ev ->Yn5 s ev rec ->
YaTV s t ev rec tail root stack ->YaS3 s t ev rec tail.
Proof.
intros D R Fr0 Sep Log(entry & final & child & cr & msg & out & At & Run & End & Ev & Cur &
Fr & Lo & Gap & Above & Size & Ptr & Q & Args & _ & _ & _ & _ & Tag & Chain & Nest & Up & Output & _).
destruct(Yb7u input ctxt s0 k entry final child cr msg out D
(Yn _ _ _ _ _ _ R At)Ev Cur Fr Lo Gap Ptr Q Run)as(E & C & Keep & Extra & Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,YMr child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite Yq in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(Yo4 entry t child cr _ _(proj2(proj2 Chain)) (proj1(Ypi _ _ _ _ _ Nest))Same).
- split.
+ refine(eq_trans(Same(cr+n2w 16)%w _)Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+ split.
* refine(YbaM s entry t ev rec Up _).
apply(Yb3L entry t ev rec rec Fr0 Sep(N.le_refl _) (YQE _ _ _ _ Up Log)).
intros a H _;apply High;lia.
* split;[unfold Yj;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _(Output Fits)).
intros a[(i & I & ->)|(i & I & ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_ & Roof & _).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+ apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+ rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold Yj;rewrite !High by(rewrite Yq by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End QaVm.

Module Qc0d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbTc QRE QY Qap QZ Qnl Qae.
Open Scope N_scope.

 
Lemma Ykzz {F}(en t:state 64 F)ev pm addr(child cm rec:word 64)bs:
YG ev ->w2n rec+104<=w2n ev ->Yj en pm 32=panSem.Word addr ->
YcL bs addr ->YbwL en ev pm ->
transfer_arguments en t cm ->w2n child+280<=w2n cm ->w2n cm+176<=w2n rec ->
exists to,Yj t cm 32=panSem.Word to /\YcL bs to /\
w2n child+280<=w2n(cm+n2w 32)%w.
Proof.
intros(Floor & Roof & _)Gap Cell Key(sender & recipient & From & To & Place)Args Above Size.
change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Floor.
exists recipient;split;[exact(proj2(Args sender recipient From To))|split].
- destruct Place as[->|Field].
+ right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with 2952790016;change scratchStart with 2952790016 in Floor.
change(dimword 64)with 18446744073709551616;lia.
+ rewrite Cell in Field;injection Field as <-;exact Key.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qc0d.

Module QIQ.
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
Import Qma QaVm QaG0 Qa9G QaYT Qaf6 QbTc Qc0d QKJ Qb9 QaIQ QaMZ Quw QY Qwg QZ Qap Qcc QQ Qab Qag Qov QmP QN Qlo Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YmC(pre t:S)bs tx msg fence first:Prop:=
Yb1 pre t bs tx msg fence first /\
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj pre msg i) /\
YfO t tx.

 
Lemma Ykos(pre en t:S)ev rec tail pm bs tx msg fence first:
Yx pre=Yx en ->YaK pre ev rec tail ->
YG ev ->w2n rec+104<=w2n ev ->Yxz en ev msg bs ->
Yj en ev 112=panSem.Word pm ->YbwL en ev pm ->
YaS3 en t ev rec tail ->Y8o en ev ->
YmC pre t bs tx msg fence first ->YbRh pre t bs tx msg fence first.
Proof.
intros Data Chain Fr Gap(p & addr & Ptr & Field & Key & _)Pm Quiet
(child & cr & cm & Now & Tag & Up & Slot & Args & Low & High & Out)
Fits(Pres & Msg & Marks).
rewrite Pm in Ptr;injection Ptr as <-.
destruct(Ykzz en t ev pm addr child cm rec bs Fr Gap Field Key Quiet Args Low High)
as(to & Dest & Safe & Place).
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YzL,YoX,record_words,Yj.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,to;exact(conj Slot(conj Dest(conj Safe(or_intror Place)))).
- rewrite Tag;discriminate.
Qed.

 
Lemma YkmT(pre en t:S)ev rec tail root stack bs tx msg fence first hp:
mapped en ->Yx pre=Yx en ->
memaddrs t=memaddrs pre ->be t=be pre ->
Yo pre hp ->w2n tx+72<=w2n hp ->w2n msg+176<=w2n hp ->w2n hp<=scratchStart ->
YfO pre tx ->YaTV en t ev rec tail root stack ->
~YmC pre t bs tx msg fence first ->YpH t.
Proof.
intros M E Dom Byte Hp Tx Msg Hi Marks
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
Above & Size & Ptr & Q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Low)Bad.
destruct(YgJ4 entry final child cm out(path_mapped _ _ _ _ M At)
Ev Ptr Q Run)as[Done|Data];[exact(YbqN final t End Done)|].
exfalso;apply Bad.
pose proof(eq_trans End Data)as Back.
assert(K:forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;rewrite(f_equal snd Back:globals t=globals entry),(f_equal snd E:globals pre=globals en);exact(Keys k I). }
assert(H:forall a,w2n a+8<=scratchStart ->memory t a=memory pre a).
{ intros a A;rewrite(f_equal fst Back:memory t=memory entry),(f_equal fst E:memory pre=memory en);apply Low;lia. }
split;[intros owns Rt;exact(Yiz pre t _ _ _ _ _ _ Rt Dom Byte K H)|split].
- intros i I;apply H;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals pre)(strlit "heap_ptr"))by(apply K;now left).
exact(YeEy pre t tx hp(eq_trans Key Hp)Tx Hi Key Dom Byte H Marks).
Qed.
End QIQ.

Module QbX8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXO QbS6 QaE4 Qxq QY QT QU QZ Qap QaE Qnl QaM QQ Qbp QN QdY Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.





Import Qbt8 Qb3A QyJ QR9 Q8v Qao Qab Qadi QJ Qbv Qgx Q44.
Import extra.


Import QLy Qbua Qhz QbV Qact Qbi Qax Qag Qak Qbq.
Import QaPg.
Lemma YgEV site(x:S)q h:
caller_path account_mark site x q h ->
forall p,preceding q=Some p ->exists y,caller_path account_mark site x p y.
Proof.
intros Path;induction Path;intros p EQ.
{ destruct site;cbn[preceding]in EQ;rewrite H in EQ;discriminate EQ. }
all:cbn[preceding]in EQ;rewrite H in EQ.
all:destruct(account_mark _)eqn:E in EQ;[injection EQ as <-;eexists;econstructor;eassumption|now apply IHPath].
Qed.

Lemma Yic8(h x:S)ev bs site args p ls rt:
mapped h ->YD x ev ->
reached(creation_prefix false)h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->
Yj x ev 112=Yj h ev 112 ->
exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\YcL bs addr.
Proof.
intros M Ev At Here(vs & Av & Look & _) (pm & addr & Ptr & Safe & Old & Now & Key)Cell.
destruct Ydgn as(Sp & Prev & Mark & Args).
assert(Site:account_mark site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(binding_spine_path account_mark YbBA YVq _ Sp h x site(proj1 M)At Site)as Path.
destruct(YgEV _ _ _ _ Path _ Prev)as(y & To).
destruct(YS3 _ _ _ _ _ _ _ _ To eq_refl)as(v & Read & Rest).
assert(X:x=set_var(strlit "msg")v y)by(inversion Rest;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate).
assert(Msg:Ya x(strlit "msg")pm).
{ rewrite X in Ev,Cell|-*.
change(YD y ev)in Ev;change(Yj y ev 112=Yj h ev 112)in Cell.
unfold Yf3,Ya7 in Read;cbn[eval]in Read;rewrite(Ydy y _ _ _ Ev)in Read.
cbn[ValWord mem_load mem_load_f]in Read.
destruct(classical_dec _)in Read;destruct(is_wf_shape _ _)in Read;try discriminate Read.
rewrite Ptr in Cell;unfold Yj in Cell;rewrite Cell in Read;injection Read as <-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite(Ycgy _ _ _ _ _ Path)in Args.
assert(A:args=[YRW]).
{ destruct site;try discriminate Site;cbn[binding_args]in Args;rewrite Site in Args;try discriminate Args.
destruct Here as(_ & <-);now injection Args. }
subst args.
assert(Actual:vs=[ValWord addr]).
{ cbn[extra.OPT_MMAP]in Av;unfold YRW in Av;cbn[eval]in Av;rewrite(Ybc _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold Yj in Now;rewrite Now in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
End QbX8.

Module QbJ9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QaeS Qcaz Qaf6 QWp QarQ Q6R Qbrt QSD QaeR Qalb QaaU QKJ Q8M QPW QaAU QaZ6 QUK QWK Qvg Qas Qxq QY QT Qkb QXl QGP Qb8 Qan Qap QbV Qbu QaE Qgx QbQ Qaj QaD Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa QN QG Qy8 Qam Qact Qaw Qa7.
Import Qbv QZ QaV.
Import QLy QUu.
Import Qaxv.
Import QhE Qel QDj.
Import QbA QaPZ QaEf QWz QgR Qma QPb Qae QcK.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).



Lemma YbcE ev rec(x z:S):
YG ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YHA x z ev ->Live ev rec(ev+n2w 112)%w x ->
Live ev rec(ev+n2w 112)%w z /\record_words x z rec.
Proof.
intros Fr Gap Before After(G & D & B & W) ((Wa & ((Rows & Cache) & aa & ak & Linked) & Tx & Saved) & Bf & Ga).
assert(Low:forall a,w2n a+8<=scratchStart ->memory z a=memory x a).
{ intros a A;apply W;intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
assert(Slots:forall i,i<=232 ->i<>144 ->i<>152 ->i<>216 ->Yj z ev i=Yj x ev i).
{ intros i Bound N1 N2 N3;unfold Yj;apply W;intros j J Eq.
apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
assert(High:YoX x z ev).
{ intros a A;apply W;intros i I;apply Yab3;[exact A|cbn in I;lia]. }
assert(Handles:forall i,i=168 \/i=176 ->Yj z ev i=Yj x ev i)by(intros;apply Slots;lia).
assert(Path:refund_path x z)by exact(refund_memory x z(conj G(conj D(conj B Low)))).
split.
2:{ intros i I;unfold Yj;apply W;intros j J Eq;apply(f_equal(@w2n 64))in Eq.
pose proof(w2n_lt ev);pose proof(w2n_lt rec);destruct Fr as(_ & Top & _).
change(w2n ev+280<=2965299200)in Top;cbn in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);lia. }
split.
2:{ split.
- unfold Yab,Y8 in Bf|-*;unfold Yj in Slots;rewrite G,!Slots by lia;exact Bf.
- unfold Y7,YaL;rewrite G;exact Ga. }
split.
- refine(proj1(Ybmx s x bs tx msg fence first ev rec(ev+n2w 112)%w Fr Gap _ x z G D B _(conj Wa(YAR x x eq_refl)))).
+ intros i I Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn[Yjf List.In]in I;lia.
+ intros a Away;apply W;intros i I;apply Away;cbn[Yjf List.In]in *;tauto.
- split.
+ split.
* split.
-- intros L Seed;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(Rows L Seed)).
-- intros w item kb Seed;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(Cache w item kb Seed)).
* exists aa,ak;exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)D B Low Handles).
+ split;[exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)D B Low)|].
exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx
(conj(conj G(conj D(conj B Low)))(conj Handles High)))).
Qed.
End Loss.
End QbJ9.

Module QcHu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Qad QtZ QdN Qqa QgW Qcj QaG Q9n Q0N QbA Qar QZ QaE QY Qe0.
Open Scope N_scope.


Import Qcd Qae QaPZ Qap QgR Qa7 Qa4.
Import HostMemory.
Import Parameters.
Import finite_map.

Lemma Yfia {F}(s:state 64 F)hp ev a b:
YeH s hp ev a b ->
let tab:=Y8(memory s)ev 168 in
tab=Yv a /\Y8(memory s)tab 48=array_order(table_arrays_at a) /\
Y8(memory s)tab 80=n2w(YcT(table_arrays_at a)).
Proof.
intros(Pa & _ & _ & _ & Ra & _)tab.
destruct(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & Header & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold tab;rewrite <-Pa;unfold Y8;unfold Yj in Order,Cap;rewrite Order,Cap;repeat split;reflexivity.
Qed.

Lemma Yhn8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b hp stop key:
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YcZ t bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
Ywu s(Y8(memory s)ev 168)key ->
Ywu t(Y8(memory t)ev 168)key.
Proof.
intros(_ & (p & R) & _)(_ & (q & T) & _)H N Grow(x & X & K).
pose proof(Yc7 s hp x H X)as ->.
destruct(Yfia s p ev a b R)as(A & B & C).
destruct(Yfia t q ev a b T)as(D & E & Fld).
exists stop;split;[exact N|].
rewrite B,C,A in K;rewrite E,Fld,D.
destruct K as[[Low|(Hi & Al & Room)]|Outer];[left;now left|left;right;repeat split;auto;lia|now right].
Qed.

Lemma YfD9(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ev a b:
YG ev ->YHA s t ev ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YcZ t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Fr(G & D & B & W)Link.
refine(Yx2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link ltac:(intros;now rewrite G)D B _ _).
- intros addr Low;apply W;intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia].
- intros i J;unfold Yj;apply W;intros j Small Eq.
apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in Small;lia.
Qed.
End QcHu.

Module Qc0e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QDj QbGM QbJ8 QJ3 Qaf6 QWp QarQ QSD QKJ Qbua QR9 QUK Qvg Qas Qxq QT QU Qkb Qan QZ Qap Qbu QaE Qgx Qaj Qnl QaD Qhk QhE Qkl QQ Qa6 Qab Qai Qao QJ Qac Qaa QN QG Qam Qaw Qae.
Import QY Qi7 QaW Qkh.
Import QbX8 QLy QUu.
Import QbJ9 QaPZ QZi QaeS Qb8 Qa7 Qke Q6R.
Import QcHu QaAl QkW QTN Q9n QbA QdN Qad.
Import QmP QOR QgR.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).



Theorem YgEE input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys Yby en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yl pre=Yl en ->Live ev rec a pre ->YHA en x ev ->
reached Yby en(Yh guestFn_get_account)g ->
Ya g(strlit "addr")target ->YcL bs target ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
Live ev rec a post /\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\
(forall i,(i=168 \/i=176) \/i=88 ->Yj post ev i=Yj pre ev i) /\
Yj post ev 216=Yj x ev 216 /\
YeG pre post bs tx msg fence first /\
(forall key,Ywu pre(Y8(memory pre)ev 168)key ->
Ywu post(Y8(memory post)ev 168)key).
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:YHA pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold YHA;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YbcE s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
assert(KeyArg:YdQ g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- refine(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z post
Fr Gap Clear Before After eq_refl eq_refl eq_refl _).
exact(Yasl input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- pose proof(YaN _ _ _ _ Path)as End;rewrite Run in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Read).
destruct(YfL g bs tx target Read KeyArg)as(Kp & Kb).
destruct(Y4R input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run ltac:(lia)St RM Floor target Kp Kb Addr)as(Preserve & High).
split.
+ intros q I;transitivity(memory x q).
* change(memory z q=memory g q);apply High;lia.
* apply(proj2(proj2(proj2 Frame)));intros i J Eq.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
subst q;cbn in J;rewrite Yq in I by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split.
2:{ split.
{ change(memory z(ev+n2w 216)%w=memory g(ev+n2w 216)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- intros owns R.
assert(Rg:=Yiz pre g bs tx msg fence first owns R(proj1(proj2 Frame)) (proj1(proj2(proj2 Frame)))
ltac:(intros key _;rewrite <-(proj1 Frame);reflexivity)
ltac:(intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia])).
destruct(Preserve owns Rg)as(more & Rz & Ext).
exists more;exact(conj(YgR z post bs tx msg fence first more eq_refl Rz)Ext).
- intros key Safe.
destruct L as((_ & (_ & aa & ak & Linked) & _) & _).
pose proof(YfD9 pre g bs pl rows n bo arr tx log builder msg fence first ev aa ak Fr Frame Linked)as AtG.
destruct(YeK g ev rec St)as(sp & Sp & Low & Cap).
destruct(Yaiy input ctxt s0 k sys g z target val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr KeyArg Fr AtG Sp ltac:(lia)Run)as(_ & AtZ).
pose proof(proj1 Linked)as(hp & _ & _ & _ & H & _ & Hi & _).
assert(Hg:Yo g hp)by(change(Yo x hp);unfold Yo;rewrite(proj1 Frame);exact H).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Path))as Mg.
destruct(Yarg g z(w2n hp)val(proj1 Mg)
(ex_intro _ hp(conj Hg(conj(N.le_refl _)Hi)))Run)as(stop & Ptr & Grow & _).
exact(Yhn8 pre z _ _ _ _ _ _ _ _ _ _ _ _ ev aa ak hp stop key Linked AtZ H Ptr Grow Safe). }
intros i J;unfold Yj;transitivity(memory x(ev+n2w i)%w).
* change(memory z(ev+n2w i)%w=memory g(ev+n2w i)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in Small;lia.
Qed.
End Loss.
End Qc0e.

Module QbpC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj Qa25 Qa5z QWp QarQ Qalb Qbgj QUK Qas Qxq QT Qel Qan Qap QCX Qbu Qgx QhE Qkl QQ Qa6 Qgf Qai Qan0 Qao QJ Qac Qag QN QG Qy8 Qaw.
Import QR9.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition Ygzk(h:S)f0 ev:Prop:=
exists u a site f args x p ls rt val z,
YG ev /\w2n u+104<=w2n ev /\
Yel ev u a /\Yen ev u a /\cellP s ev u a(memory s a) /\
(f=strlit "get_account" \/f=strlit "is_account_alive") /\YJ site f args /\
reached(before_mark YbU(Yh f0))h site x /\Live ev u a x /\
QJ.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.

Theorem YaI4 input ctxt s0 k sys h op ev lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->mapped h ->Yl h=Yl s ->Y7 s ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YgzU s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Ygzk h f0 ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op Mh E Arena Root Ix
(rec & a & site & f & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Names & Here & At & LiveX & Enter & Run & Cold & Site & Bad & Sender & Lost).
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|Other].
{ exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
exfalso.
assert(Mark:price_leaf site=true).
{ destruct Names as[W|[->|N]];[rewrite(proj1(Site W));reflexivity| |contradiction].
unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(proj1(Yaa7 op Op))
h x site(proj1 Mh)At Mark)as(mid & Price & Tail).
assert(Entry:YlM h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)
(conj(YIR bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
(proj1 Cell)Root)Ix)). }
destruct(Yaxf op h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js & Orig).
apply(YdNq input ctxt s0 k sys h mid x f0 YbU(Ygx op) (paid_tail op)
site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order
(proj2(Yaa7 op Op))Mh Fr Js Orig Price Tail Mark).
exists f,args,p,ls,rt;exact(conj Here(conj Enter(conj Cold(fun Eq _=>Bad Eq)))).
Qed.
End Loss.
End QbpC.

Module Qbrz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj Qa25 Qa5z QWp QarQ Qalb Qbgj QUK Qas Qxq QT Qel Qan Qap QCX Qbu Qgx QhE Qkl QQ Qa6 Qgf Qai Qan0 Qao QJ Qac Qag QN QG Qy8 Qaw.
Import Qaa Qab QU QJ3 Qvg Qnl Qkb Qaj QaD Qam QbpC.
Import QR9.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition Ycu1(h:S)f0 ev:Prop:=
exists u a site f args x p ls rt val z,
YG ev /\w2n u+104<=w2n ev /\
Yel ev u a /\Yen ev u a /\cellP s ev u a(memory s a) /\
(f=strlit "get_account" \/f=strlit "is_account_alive") /\YJ site f args /\
reached(before_mark YbU(Yh f0))h site x /\Live ev u a x /\
QJ.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "get_account" ->~exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\
YcL bs addr) /\(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.


Theorem YaJX input ctxt s0 k sys h f0 ev lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ygzk s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Ycu1 h f0 ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout
(rec & a & site & f & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Names & Here & At & LiveX & Enter & Run & Sender & Lost).
exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split].
intros -> (target & Addr & Mode);apply Lost.
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
refine(Yasl input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr _ Le Run).
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
Qed.
End Loss.
End Qbrz.

Module QciQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj Qa25 Qa5z QWp QarQ Qalb Qbgj QUK Qas Qxq QT Qel Qan Qap QCX Qbu Qgx QhE Qkl QQ Qa6 Qgf Qai Qan0 Qao QJ Qag QN QG Qy8 Qaw.
Import Qaa Qab QU QJ3 Qvg Qnl Qkb Qaj QaD Qam QbpC.
Import QR9.
Import Qbrz Qbua Qaf6 Q8v QaE QSD Qac.
Import Q7M.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Definition YePf(h:S)f0 ev:Prop:=
exists u a site args x p ls rt val z,
YG ev /\w2n u+104<=w2n ev /\
Yel ev u a /\Yen ev u a /\cellP s ev u a(memory s a) /\
YJ site(strlit "is_account_alive")args /\
reached(before_mark YbU(Yh f0))h site x /\Live ev u a x /\
QJ.entry_call x(strlit "is_account_alive")args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w /\
~Live ev u a z.


Theorem YkA2(h:S)op ev:
(op=241 \/op=242) ->mapped h ->YD h ev ->Yl h=Yl s ->
Y7 s ->Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Yxz s ev msg bs ->
Ycu1 s bs pl rows n bo arr tx log buf address msg fence first lo h(Yaz op)ev ->
YePf h(Yaz op)ev.
Proof.
intros Op M Ev E Ga Root Tables Loc
(rec & a & site & f & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Names & Here & At & LiveX & Enter & Run & Bad & Site & Lost).
destruct Names as[->| ->].
- exfalso;apply(Bad eq_refl).
refine(Yg36 op h x ev bs site args p ls rt Op M Fr Ev At(Site eq_refl)Here Enter _).
exact(YcWI s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX))))).
- exists rec,a,site,args,x,p,ls,rt,val,z;repeat first[assumption|split].
exact(YVW op h ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args p ls rt At Here Enter).
Qed.
End Loss.
End QciQ.

Module QbwM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj Qa25 Qa5z QWp QarQ Qalb Qbgj QUK Qas Qxq QT Qel Qan Qap QCX Qbu Qgx QhE Qkl QQ Qa6 Qgf Qai Qan0 Qao QJ Qac Qag QN QG Qy8 Qaw.
Import Qaa Qab QU QJ3 Qvg Qnl Qkb Qaj QaD Qam QbpC.
Import QR9.
Import QciQ QbJ8 Qae QZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem YaIG input ctxt s0 k sys h f0 ev lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YePf s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout
(rec & a & site & args & x & p & ls & rt & val & z &
Fr & Gap & Clear & Hand & Cell & Here & At & LiveX & Enter & Run & Addr & Lost).
apply Lost.
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
refine(Yc04 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr _ Le Run).
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Loss.
End QbwM.

Module QbTd.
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
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QrP QbqY Qbe.
Example single_quote_read_only:arithmetic_read_only(arithmetic_reader 5)(Yh guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgtM {F}(s t:state 64 F)key sh es q rv:
mapped s ->evaluate(DecCall key sh(strlit "extend_memory_cost1")es q,s)=(Some(panSem.Return rv),t) ->
exists f d(mid last:state 64 F),mapped mid /\Yx mid=Yx s /\
locals mid=locals s |+ (key,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\
w2n d<137438953472 /\w2n d mod 32=0 /\
forall ev cur a b c h i j k l,YG ev ->YD s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
extra.OPT_MMAP(eval s)es=Some[YiK a b c h;YiK i j k l] ->f<>Yjz ->
Yhb i j k l=n2w 0 \/w2n(Yhb a b c h)+w2n(Yhb i j k l)<=w2n cur+w2n d.
Proof.
intros M Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & _).
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YgM);(strlit "size",YgM)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YaxF entry z val(proj1 M)Body)as(f & d & -> & Bound).
destruct(Ybnn entry z _(proj1 M)Body)as(f' & d' & Eq & Al);injection Eq as <- <-.
pose proof(Ydf _(YbP 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end.
split;[exact(YP _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[exact Bound|split;[exact Al|]]]]]].
intros ev cur a b c h i j k l Fr Ev Cell A Operands Fin;rewrite Args in Operands;injection Operands as ->.
exact(Ya9H entry z ev cur a b c h i j k l f d M Fr Ev Cell A eq_refl eq_refl Body Fin).
Qed.
End QbTd.

Module QbGN.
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
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QbTd QaQZ QaB QaJ Qak Qcf.
Theorem YeCE {F}(s t:state 64 F)ev cur a b c h i j k l fee delta:
mapped s ->YG ev ->YD s ev ->Yj s ev 32=panSem.Word cur ->
w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "s2")=Some(YiK a b c h) ->FLOOKUP(locals s)(strlit "n2")=Some(YiK i j k l) ->
evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>Yjz ->Yhb i j k l=n2w 0 \/
w2n(Yhb a b c h)+w2n(Yhb i j k l)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Roof Al Off Size Run Fin.
destruct(YgtM _ _ _ _ _ _ _ M Run)as(f & x & m & u & Mm & Dm & Lm & Tail & X & AX & _).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=Yjz)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=Yjz))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved & q & Read & B & _).
assert(Em:YD m ev)by(unfold YD;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yj m ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(Yf3 32)=Some saved)in Read;rewrite(YeC m ev 32 cur Em(Yca m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as <-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaB store _ _ _ _ eq_refl B)as(v & First & After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbE entry v _ _ _ _(Ydy entry _ ev 32 Em)W First)))as Cell.
destruct(Ybi _ _ _ _ First)as(Lv & Gv).
assert(EvV:YD v ev)by(unfold YD;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(YgtM _ _ _ _ _ _ _(YP _ entry _ _ First Mm)After)as(g & y & m2 & u2 & Mm2 & D2 & Lm2 & Rest2 & Y & AY & Cover).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaB store _ _ _ _ eq_refl Rest2)as(fin & Second & Last)end.
pose proof(proj1(Ybi _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=Yjz)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=Yjz))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply Yuw in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as <- <-.
assert(NZ:g<>Yjz)by(intro Eq;assert(T:bool_decide(g=Yjz)=true)by(now apply bool_decide_spec);congruence).
specialize(Cover ev(cur+x)%w a b c h i j k l Fr EvV Cell Align).
assert(Args:extra.OPT_MMAP(eval v)[Var Local(strlit "s2");Var Local(strlit "n2")]=Some[YiK a b c h;YiK i j k l]).
{ cbn[extra.OPT_MMAP eval];rewrite Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;rewrite Lm,!FLOOKUP_UPDATE;cbn;rewrite Off,Size;reflexivity. }
destruct(Cover Args NZ)as[Z|H];[now left|right];rewrite Add in H;unfold word_add;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbGN.

Module QduK.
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
Definition log_base_expr : exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].


Import Qa0 Qrm QdQ QqL Qql Qag QbGN QaE.
Definition YhYM tail:=DecCall(strlit "need")One(strlit "add_sat")
[Var Local(strlit "access_cost");RField 0(Var Local(strlit "x"))]
(Seq(discard "charge_gas"[Var Local(strlit "need")])tail).
Theorem Yj3M {F}(s t:state 64 F)ev gas access fee delta tail rv:
code s=Yi ->YD s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
Ya s(strlit "access_cost")access ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(YhYM tail,s)=(Some(panSem.Return rv),t) ->
fee<>Yjz /\exists after:word 64,w2n after+w2n access+w2n fee=w2n gas.
Proof.
intros C Ev Gas Budget X Q Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Add & Tail & End).
cbn[extra.OPT_MMAP eval]in Args;rewrite X,Q in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(Ybkq entry mid access v eq_refl Add)as(need & -> & _).
pose proof(@Yf6 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:Ya u(strlit "need")need)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Tail)as(args & sub & lx & rt & ret & paid & Arg & Lookup & Pay & Rest).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as <-.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)C)).
rewrite Cu,Yagr in Lookup;injection Lookup as <- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(YfBx _ _ _ Pay)as(e & before & Active & Read & Old).
assert(Eu:YD pay ev)by(unfold YD;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold YD in Eu;rewrite Eu in Active;injection Active as <-.
unfold Yj in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as <-.
destruct(Y45 pay paid ev gas need ret Eu eq_refl Read Pay)as(after & Cell & Debit).
assert(NZ:ValWord need<>ValWord Yjz)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(Y8g entry mid access fee(ValWord need)eq_refl eq_refl Add NZ)as(sum & Eq & Total);injection Eq as <-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|exists after;lia].
Qed.
End QduK.

Module QbX9.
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
Definition log_base_expr : exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].


Import Qa0 Qrm QdQ QqL Qql QbGN QaE.
Import QduK QahO Qap Qoj Qabx Qag QeT.
Lemma YePd {F}(s t:state 64 F)ev gas fee delta tail rv:
code s=Yi ->YD s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(Y0z tail,s)=(Some(panSem.Return rv),t) ->
fee<>Yjz /\w2n fee+100<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init & last & [= <-] & Run & ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in *.
destruct(Ydl _ _ _ _ _(Qhj.YK8(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)YayR eq_refl)Run)as(after & Step & Next).
assert(Data:=@Yf6 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)YayR eq_refl first after _ C Step).
assert(Ea:YD after ev)by(unfold YD;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yj after ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Ylc(strlit "x")YayR eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
assert(Access:exists a,Ya after(strlit "access_cost")a /\100<=w2n a).
{ rewrite(evaluate_eqn YayR)in Step;unfold YayR at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]| |]|];try discriminate Step;destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[injection Step as <-|discriminate Step].
exists(n2w 3000);split;[unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|change(100<=3000);lia].
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as <-;exists(n2w 100);split;[unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|reflexivity]. }
destruct Access as(a & A & Floor);destruct(Yj3M after last ev gas a fee delta tail rv Ca Ea Ga Small A Xa Next)as(Fin & bal & Total);split;[exact Fin|lia].
Qed.
End QbX9.

Module Qc0f.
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
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.

Import QcqY Qbc5 QbbX QbqY QrP.
Import QcVu Qb8P.
Definition YePw(cur fee delta:word 64)(gas:N):=let extent:=w2n cur+w2n delta in
YSc(extent/32)+(gas-w2n fee)<=200000000 /\extent<=10215424.
Lemma Yj3L cur fee delta gas:
w2n cur mod 32=0 ->w2n delta mod 32=0 ->
YSc((w2n cur+w2n delta)/32)=YSc(w2n cur/32)+w2n fee ->
YSc(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->YePw cur fee delta gas.
Proof.
intros Al D Price Budget Paid;unfold YePw.
assert(B:YSc((w2n cur+w2n delta)/32)<=200000000)by lia.
pose proof(Ygom _ _ B)as Words;rewrite block_memory_words_checked in Words.
assert(A:(w2n cur+w2n delta)mod 32=0)by(rewrite N.add_mod by discriminate;rewrite Al,D;reflexivity).
pose proof(N.div_mod(w2n cur+w2n delta)32 ltac:(discriminate));split;lia.
Qed.
End Qc0f.

Module QctX.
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
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QbTd QaQZ QaB QaJ Qak Qcf.
Import Qb2c Qb8P Qbc5 Qc0f.
Theorem YePs {F}(s t:state 64 F)ev cur fee delta gas:
mapped s ->YG ev ->YD s ev ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
YSc(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->YePw cur fee delta gas.
Proof.
intros M Fr Ev Len Roof Al Run Budget Paid.
assert(Fin:fee<>Yjz)by(intro E;subst fee;change(w2n Yjz)with 18446744073709551615 in Paid;lia).
destruct(Ydkq _ _ _ _ _ _ _ M Run)as(f & x & m & u & Mm & Dm & Lm & Tail & X & AX & FirstPrice).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=Yjz)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=Yjz))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved & q & Read & B & _).
assert(Em:YD m ev)by(unfold YD;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yj m ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(Yf3 32)=Some saved)in Read;rewrite(YeC m ev 32 cur Em(Yca m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as <-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaB store _ _ _ _ eq_refl B)as(v & First & After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbE entry v _ _ _ _(Ydy entry _ ev 32 Em)W First)))as Cell.
destruct(Ybi _ _ _ _ First)as(Lv & Gv).
assert(EvV:YD v ev)by(unfold YD;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(Ydkq _ _ _ _ _ _ _(YP _ entry _ _ First Mm)After)as(g & y & m2 & u2 & Mm2 & D2 & Lm2 & Rest2 & Y & AY & SecondPrice).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaB store _ _ _ _ eq_refl Rest2)as(fin & Second & Last)end.
pose proof(proj1(Ybi _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=Yjz)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=Yjz))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply Yuw in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as <- <-.
assert(NZ:g<>Yjz)by(intro Eq;assert(T:bool_decide(g=Yjz)=true)by(now apply bool_decide_spec);congruence).
assert(NF:f<>Yjz)by(intro Eq;assert(T:bool_decide(f=Yjz)=true)by(now apply bool_decide_spec);congruence).
destruct(FirstPrice ev cur Fr Ev Len Al NF)as(Px & Fx).
destruct(SecondPrice ev(cur+x)%w Fr EvV Cell Align NZ)as(Py & Gy).
assert(Fsum:w2n(f+g)%w=w2n f+w2n g)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Dsum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Axy:w2n(x+y)%w mod 32=0)by(rewrite Dsum,N.add_mod by discriminate;rewrite AX,AY;reflexivity).
apply(Yj3L cur(f+g)%w(x+y)%w gas Al Axy);try assumption.
rewrite Add in Py;rewrite Dsum,Fsum,N.add_assoc,Py,Px;lia.
Qed.

Import QbGN.
End QctX.

Module QbON.
Import Qac.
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
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QbTd QaQZ QaB QaJ Qak Qcf.
Import QbGN QbX9 QahO Qhw QbF3 QacB Qabx QcK Qgx Qy8 QaM Qbp Ql4 QeK QJ.
Import QctX.
Definition YavX key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2")
[Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")]
(DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](Y0z tail)).
Definition Yb1T(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "extend_memory_cost2")|_=>false end.


Theorem Yj3o {F}(s t:state 64 F)ev gas cur key tail rv:
mapped s ->YG ev ->YD s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(YavX key tail,s)=(Some(panSem.Return rv),t) ->
exists a b c d i j k l fee delta(u last:state 64 F),
FLOOKUP(locals s)(strlit "out_start")=Some(YiK a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(YiK i j k l) /\
reached(YavX key tail)s(Y0z tail)u /\
FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y0z tail,u)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\YAr[strlit "out_start";strlit "out_size"]s u /\ Yx u=Yx s /\
w2n fee+100<=w2n gas /\w2n delta<274877906944 /\
(Qbc5.YSc(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & q & Args & L & Body & Tail & End).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YavX key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",YgM);(strlit "n1",YgM);(strlit "s2",YgM);(strlit "n2",YgM)],(Y5t,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Types in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(a & b & c & d & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(i & j & k & l & ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(Ycw9 entry z value C Body)as(f & delta & -> & Limit).
pose proof(YciT entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args & prog & form & sh & w & warm & last & Arg & Look & Call & Region & Back).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YaEU st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YD u ev)by(unfold YD;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(YePd u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin & Paid).
assert(Slots:YAr[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(Qbc5.YSc(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(YePs entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(YeCE entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End QbON.

Module Qb3B.
Import Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQy QTa Qrq QT QN QQ Qap QY Qvf QeN Qa9h Qgx QhF Qbc QaF QaX Qak Qat QeK Qhz Qbh Q33 Qam Qbq Qeq QcZ Qh1 Qa7 QU QJ QbA QxF QuE.
Open Scope N_scope.
Lemma Yguj {F}(s t:state 64 F)key f args ev cost:
Yrh f=Some cost ->mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yw5 s t key f args ->globals t=globals s /\forall off,off<232 ->off<>16 ->Yj t ev off=Yj s ev off.
Proof.
intros Check M Fm Ev(vs & b & ls & sh & rv & z & Args & Look & Run & ->).
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold Yrh in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *;destruct(Yj en ev 16)as[sp]eqn:S.
assert(R:eval en(Yf3 16)=Some(ValWord sp))by(apply(YeC en ev 16 sp Ev);[apply(Yca en ev 16 M Fm);lia|exact S]).
destruct(YDF en z ev sp rv Ev R Run)as(G & _ & Other);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory en(ev+n2w off)%w).
apply(Other(ev+n2w off)%w);intro Eq;apply(f_equal w2n)in Eq;rewrite !QZ.Yq in Eq by lia;lia.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Ywr(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(G & Mem);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory s(ev+n2w off)%w).
apply(Mem(ev+n2w off)%w);left;rewrite YvO by lia;lia.
Qed.
Theorem Yg2m {F} fuel p root(start s t:state 64 F)ev ret tail n:
scan_message_operands fuel p=(tail,n) ->mapped s ->YG ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last /\globals u=globals s /\
forall off,off<232 ->off<>16 ->Yj u ev off=Yj s ev off.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Site E.
Ltac same_pricing_scan S st last:=injection S as <- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]].
- same_pricing_scan Scan s t.
- destruct p;try solve[same_pricing_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn[scan_message_operands]in Scan;destruct(Yrh f)as[cost|]eqn:Price;[|same_pricing_scan Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in * end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yw5 s mid key f es)by(exists vs,b,ls,rt,val,z;auto)end.
destruct(Yguj s mid _ f _ ev cost Price M Fm Ev Bind)as(G & Keep).
destruct(IH rest mid last q consumed Next(YP _ _ _ _ Call M)Fm(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))G)Ev)At Body)as(u & final & R & Tail & Exit & Gu & Cells).
exists u,final;split;[exact R|split;[exact Tail|split;[rewrite End;exact Exit|split;[exact(eq_trans Gu G)|intros off B D;rewrite Cells,Keep by assumption;reflexivity]]]].
Qed.
End Qb3B.

Module Qb3C.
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
Import Q29 Qoj QcK Qah Qce QaB Qcf QaE Qmj Qav Q9c.
Theorem Ye1v {F}(s t:state 64 F)ev len delta rv:
mapped s ->YG ev ->YD s ev ->Yj s ev 32=panSem.Word len ->
Ya s(strlit "expand_by")delta ->evaluate(YcX,s)=(Some(panSem.Return rv),t) ->
Yj t ev 32=panSem.Word(len+delta)%w.
Proof.
intros M Fr Ev L D Run;rewrite expansion_split in Run.
assert(G:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(delta=n2w 0)then n2w 1 else n2w 0)))by(cbn[expand_quantity eval];rewrite D;reflexivity).
destruct(Y3u s t _(panLang.Return(panLang.Const(n2w 0)))expansion_decls rv eq_refl Run)as(w & Test & Path);rewrite G in Test;injection Test as <-.
destruct(bool_decide(delta=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst delta;rewrite(proj1 WORD_ADD_0).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Path.
apply YoG in Path;subst t;exact L.
- change(evaluate(expansion_decls,s)=(Some(panSem.Return rv),t))in Path;unfold expansion_decls in Path.
destruct(returned_decl _ _ _ _ _ _ _ Path)as(v1 & u1 & R1 & B1 & ->).
rewrite(YeC s ev 32 len Ev(Yca s ev 32 M Fr ltac:(lia)eq_refl)L)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cs:=st)in R3 end.
assert(CL:Ya cs(strlit "len")len)by(apply Yav;[discriminate|apply YaS]).
assert(CD:Ya cs(strlit "expand_by")delta)by(apply Yav;[discriminate|apply Yav;[discriminate|exact D]]).
change(eval cs(Y2D "len" "expand_by")=Some v3)in R3;rewrite(Y0D _ _ _ _ _ CL CD)in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?st)=_=>set(entry:=st)in B3 end.
assert(New:Ya entry(strlit "nlen")(len+delta)%w)by apply YaS.
unfold capacity_body,Ybey in B3.
destruct(YaB(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(v & Grow & Tail).
destruct(YaB(YEx clear_address expand_quantity)_ _ _ _ eq_refl Tail)as(z & Clear & End).
destruct(YcM _ _ _ _ _ _ End)as(final & Put & Ret);apply YoG in Ret;subst u3.
assert(NE:Ya z(strlit "nlen")(len+delta)%w).
{ unfold Ya;rewrite(Ylc(strlit "nlen")(YEx clear_address expand_quantity)eq_refl v z None Clear Logic.I),(Ylc(strlit "nlen")(If expansion_cond growth_arm panLang.Skip)eq_refl entry v None Grow Logic.I);exact New. }
pose proof(Yao(strlit "ev")Yme(proj1 active_writer_table) ((If expansion_cond growth_arm panLang.Skip),entry) (proj1 M)eq_refl _ _ Grow)as Ev1.
pose proof(Yao(strlit "ev")Yme(proj1 active_writer_table) (YEx clear_address expand_quantity,v) (eq_trans(evaluate_code_invariant _ _ _ _ Grow)(proj1 M))eq_refl _ _ Clear)as Ev2.
assert(Ez:YD z ev)by(exact(eq_trans Ev2(eq_trans Ev1 Ev))).
exact(proj1(proj2(YbE z final _(Var Local(strlit "nlen"))_(len+delta)%w(Ydy z _ ev 32 Ez)NE Put))).
Qed.
End Qb3C.

Module QaMl.
Import Qac.
Import QjN.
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
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QbTd QaQZ QaB QaJ Qak Qcf.
Import QbGN QbX9 QahO Qhw QbF3 QacB Qabx Qgx Qy8 QaM Qbp Ql4.
Import QbON QWy Qci Qbu QJ QOU Qa2 QbV Qbw ProtectedGlobal Qjb QXc Qaa Qab Qce Qah QcK Qa7.
Import Qb3B QTa QjR.
Import Qb3C QrS Qgg Qb2b QhS Qdr Qwn Qa8.
Definition Yqw(p:prog 64):=match p with
| Seq(panLang.Call _ f _)_ => bool_decide(f=strlit "extend_memory")
| _ => false end.
Definition YcuX:=[strlit "x";strlit "out_start";strlit "out_size"].
Definition YaXL op:=Y0z(after_access(Yh(Yaz op))).
Definition YapX op:=match prefix_target Yqw YcuX(YaXL op)with
| Some(Seq _ tail)=>tail | _=>panLang.Skip end.
Lemma YgzH op:op=244 \/op=250 ->
prefix_target Yqw YcuX(YaXL op)=Some(Seq(discard "extend_memory"[YZ8])(YapX op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem YgzG {F} op(s t:state 64 F)rv fee delta:
(op=244 \/op=250) ->code s=Yi ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(YaXL op,s)=(Some(panSem.Return rv),t) ->
exists caller en closed next last result,
reached(YaXL op)s(Seq(discard "extend_memory"[YZ8])(YapX op))caller /\
YAr YcuX s caller /\reached(YaXL op)s YcX en /\
Ya en(strlit "expand_by")delta /\evaluate(YcX,en)=(Some(panSem.Return result),closed) /\
reached(YaXL op)s(YapX op)next /\Yx next=Yx closed /\
locals next=locals caller /\ evaluate(YapX op,next)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\(exists finish,evaluate(before_mark Yqw(YaXL op),s)=(None,finish) /\Yx finish=Yx en).
Proof.
intros Op C Qu Run.
destruct(YgP _ _ _ _(YgzH op Op)_ _ _ _ _(reached_root _ s)Run)as(caller & endc & Path & At & Slots & Site).
destruct(Yjy _ _ _ _ _ Path _ _ Site)as(z & Z & Exit);rewrite Run in Z;injection Z as <-.
destruct(YfW _ _ _ _ _ Path)as(finish & Prefix & Data).
destruct(Yp5 _ _ _ _ _ _ Site)as(vs & p & ls & rt & result & closed & Args & Look & Body & Rest).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots(strlit "x")ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:QJ.entry_call caller(strlit "extend_memory")[YZ8]p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[YZ8]=Some vs)in Args;unfold YZ8,Y6l in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Cc:code caller=Yi)by(now rewrite(YlG _ _ _ _ At)).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|exists finish;split;[exact Prefix|exact Data]]]]]].
Qed.
End QaMl.

Module QcHv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qd6 Qbe Qh1 Qaa3 QDj QaDU QPb QKJ Qaqy QaHz QR9 QWK QaAo Qxq Qxl QY QT Qnv Qel QcK QZ Qap QbV Qbu QbQ QhE QTs QFp Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab Q3J Qao QJ Qbv Qag QbA Qj6 QN Qam Qaw.
Import Q6R Qkb QaMl.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).
Local Abbreviation Inv:=(fun x=>Live x /\record_words o x rec).

Theorem YePp(e y:state 64 F)f0 r mark:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(mark=sender_site \/mark=Yqw) ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
YcC(before_mark YbU(Yh f0))e Inv site f args) ->
Inv e ->evaluate(before_mark mark(before_mark YbU(Yh f0)),e)=(r,y) ->YaU r ->Inv y.
Proof.
intros Kind M Cut Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YchZ o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ Yakl extra YqI r _ _ M _ _).
- destruct Kind as[->| ->];destruct Cut as[->| ->];vm_compute;reflexivity.
- intros f B;unfold Yakl in B;apply andb_true_iff in B as[B Ne].
unfold YRE,cc_bnd in B;unfold extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+ apply bool_decide_spec in H;subst f;discriminate Ne.
- intros q f args Name Call x0 p0 ls0 rt0 rr last R0.
destruct(YgN mark _ _ _ _ _ _ _ _(reached_root _ e)R0 Call)as(site & Full & Here).
assert(W:YcC(before_mark YbU(Yh f0))e Inv site f args).
2:{ exact(W x0 p0 ls0 rt0 rr last Full). }
destruct Name as[Wr|Ext].
+ refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+ unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
* apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
* apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix & W)En Body Flow.
split.
{ exact(Yby2 o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & Fw).
pose proof(YF7(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite <-(W i I);unfold Yj;apply Keep;intros j J Eq.
pose proof(Ybxe ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No;congruence.
Qed.
End Prefix.
End QcHv.

Module QcaB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qbe Qh1 Qaa3 QDj QPb QWK QaAo QRW Qxl QY QT Qnv Qel QcK QZ Qap QaF QbV Qbu QaE QbQ QhE Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab QaMl Qao QJ Qbv Qag QbA Qj6 QkZ QN QB3 Qam Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Definition Ydjn p:=before_mark Yqw(YdN p).
Definition YdDA:=List.map strlit["warm_address";"calculate_delegation_cost";"ext_code_of"].
Definition YeEW f:=YGO f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||
bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked") ||Ydv YdDA f.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Lemma YghW(x z:state 64 F)dst val r:
YuS[72;184]dst val=true ->YD x ev ->
evaluate(panLang.Store dst val,x)=(r,z) ->YaU r ->Yj z ev 32=Yj x ev 32.
Proof.
intros Sq Ev Run Flow.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev ptr v Sq Ev A V)as(i & wv & In & -> & ->).

unfold Yj;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run))).
intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.

Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).
Local Abbreviation Inv:=(fun x=>Live x /\Yj x ev 32=Yj o ev 32).

Lemma YghV(e y:state 64 F)code r(extra:mlstring->bool):
Yj7 YqI(effect_function(fun f=>YeEW f ||extra f)5)code=true ->
mapped e ->
(forall site f args,(Ydv YdDA f=true \/extra f=true) ->YJ site f args ->
YcC code e Inv site f args) ->
Inv e ->evaluate(code,e)=(r,y) ->YaU r ->Inv y.
Proof.
intros Check M Writers Ie Run Flow.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg & Cell) & Px) & Bf & Ga).
assert(H:Yk5 x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YTG o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YoX;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base & W);split;[exact(T x z E D B Base)|].
unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact W. }
refine(Yzp _ e Inv T0 _(Yoq _ _ Inv T0(fun f=>YeEW f ||extra f)_ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix & W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:(f=strlit "stack_pop" \/f=strlit "charge_gas") ->Yj z ev 32=Yj o ev 32).
{ intros[->| ->];rewrite <-W.
- pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YEh Look)as ->.
exact(Y1J(set_locals ls(dec_clock x))z ev r0 Mx Fr Ev Body Fl 32(or_intror(or_introl eq_refl))).
- exact(YFB x z(strlit "charge_gas")args p ls rt ev r0 ltac:(vm_compute;reflexivity)Mx Ev Enter Body 32(or_intror(or_introl eq_refl))). }
apply orb_true_iff in B as[B|Ex].
2:{ exact(Writers site f args(or_intror Ex)Here x p ls rt r0 z At Full Enter Body Fl). }
unfold YeEW in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;split;[split|apply Step;tauto].
* exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split;[split|apply Step;tauto].
* exact(YahM o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(YuX _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ rewrite <-W;unfold Yj.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YcaN o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa & Pln).
exact(conj Wa(Move x z Pln Px)).
+ exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At(Ix & W0)Body Fl;destruct q;try discriminate Sp.
split.
2:{ rewrite <-W0.
exact(YghW x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(YarP x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Lemma length_step(e y:state 64 F)f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydv YdDA f=true ->YJ site f args ->
YcC(Ydjn(Yh f0))e Inv site f args) ->
Inv e ->evaluate(Ydjn(Yh f0),e)=(r,y) ->YaU r ->Inv y.
Proof.
intros Kind M Writers.
refine(YghV e y _ r(fun _=>false)_ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros site f args[W|E];[exact(Writers site f args W)|discriminate].
Qed.
End Prefix.
End QcaB.

Module QbKa.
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
Import Qdr QboA QY QT QU QgZ Qak QaE Qoj QdQ Qhj Qrm Qat QqL Qql Qag QN QaX QahO Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Theorem Yj2F {F}(s t:state 64 F)ev gas fee delta tail rv:
code s=Yi ->YD s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(Yb4a tail,s)=(Some(panSem.Return rv),t) ->
fee<>Yjz /\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Budget Q Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Add & Tail & End).
cbn[extra.OPT_MMAP eval YG4]in Args;rewrite Q in Args.
destruct(FLOOKUP(locals s)(strlit "access_cost"))as[[[a]| |]|]in Args;
destruct(FLOOKUP(locals s)(strlit "transfer_cost"))as[[[b]| |]|]in Args;try discriminate Args.
change(Some[ValWord(a+(b+n2w 0))%w;ValWord fee]=Some vs)in Args.
set(access:=(a+(b+n2w 0))%w)in *;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(Ybkq entry mid access v eq_refl Add)as(need & -> & _).
pose proof(@Yf6 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:Ya u(strlit "need")need)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Tail)as(args & sub & lx & rt & ret & paid & Arg & Lookup & Pay & Rest).
cbn[YG4 extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as <-.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)C)).
rewrite Cu,Yagr in Lookup;injection Lookup as <- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(YfBx _ _ _ Pay)as(e & before & Active & Read & Old).
assert(Eu:YD pay ev)by(unfold YD;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold YD in Eu;rewrite Eu in Active;injection Active as <-.
unfold Yj in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as <-.
destruct(Y45 pay paid ev gas need ret Eu eq_refl Read Pay)as(after & Cell & Debit).
assert(NZ:ValWord need<>ValWord Yjz)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(Y8g entry mid access fee(ValWord need)eq_refl eq_refl Add NZ)as(sum & Eq & Total);injection Eq as <-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|lia].
Qed.

Definition Yd0N:=If(Cmp Equal(YG4 "vz") (panLang.Const(n2w 0)))
(Assign Local(strlit "transfer_cost") (panLang.Const(n2w 11300)))panLang.Skip.
Definition YYg(cc:bool)tail:=
Dec(strlit "access_cost")One(panLang.Const(n2w 100)) (Seq YayR
(if cc then DecCall(strlit "vz")One(strlit "u256_is_zero") [YG4 "value"] (YavB tail)
else YavB tail)).
Lemma YgAZ {F}(s t:state 64 F)ev gas fee delta tail rv:
code s=Yi ->YD s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(YavB tail,s)=(Some(panSem.Return rv),t) ->
fee<>Yjz /\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init & last & [= <-] & Run & ->).
set(first:=set_var(strlit "transfer_cost")(ValWord(n2w 0))s)in *.
destruct(Ydl _ _ _ _ _(Qhj.YK8(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Yd0N eq_refl)Run)as(after & Step & Next).
assert(Data:=@Yf6 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Yd0N eq_refl first after _ C Step).
assert(Ea:YD after ev)by(unfold YD;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yj after ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Ylc(strlit "x")Yd0N eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
exact(Yj2F after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.

Lemma Ygzr {F} cc(s t:state 64 F)ev gas fee delta tail rv:
code s=Yi ->YD s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(YYg cc tail,s)=(Some(panSem.Return rv),t) ->
fee<>Yjz /\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init & last & [= <-] & Run & ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in *.
destruct(Ydl _ _ _ _ _(Qhj.YK8(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)YayR eq_refl)Run)as(after & Step & Next).
assert(Data:=@Yf6 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)YayR eq_refl first after _ C Step).
assert(Ea:YD after ev)by(unfold YD;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yj after ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Ylc(strlit "x")YayR eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
destruct cc.
- destruct(Ya8 _ _ _ _ _ _ _ _ Next)as(vs & pc & ls & sh & v & mid & fin & Args & L & Body & Tail & End).
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Ca,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@Yf6 F(fun _=>false)
ltac:(intros f Bad;discriminate Bad)(Yh guestFn_u256_is_zero)eq_refl st mid _ Ca Body)as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
refine(YgAZ u fin ev gas fee delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Body)Ca)_ _ Small _ Tail).
+ unfold YD;rewrite(f_equal snd D:globals u=globals after);exact Ea.
+ unfold Yj;rewrite(f_equal fst D:memory u=memory after);exact Ga.
+ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Xa.
- exact(YgAZ after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.
End QbKa.

Module QbzG.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qbz QbB Qax QN QT Q0w Qbi.
Import words.
Import QaMl Qbu Qci Qact QbV Qaa Qa8 Qgx QkZ Qbp Qag.
Local Opaque evaluate Yi guestAst.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_sequence_spine(p:prog 64):bool:=
if mark p then match p with Seq a b=>excludes_site mark allowed a &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_sequence_spine b
|Dec _ _ _ b=>checked_sequence_spine b|DecCall _ _ f _ b=>allowed f &&checked_sequence_spine b|_=>false end.
Hypothesis closed:forallb(YaE mark allowed)(functions guestAst)=true.
Lemma sequence_spine_path {F} p:checked_sequence_spine p=true ->forall(s t:state 64 F)goal,
code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(Ye5 _ _ _ _ C Edge)as Cu;
cbn[checked_sequence_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+ pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ pose proof(YaT mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(YaT mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaT mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.

Open Scope N_scope.
Import ListNotations.
Definition expansion_bad:=Eval vm_compute in grow_bad Yqw[]20.
Definition Yduu f:=negb(Ydv expansion_bad f).
Example expansion_closed:forallb(YaE Yqw Yduu)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example expansion_path_checked op:(op=244 \/op=250) ->
checked_sequence_spine Yqw Yduu(Yh(Yaz op))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Fixpoint expansion_first(p:prog 64):bool:=
if Yhe p then false else
if Yqw p then true else
match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_first b|_=>false end.

Lemma YjLH p:expansion_first p=true ->
before_mark Yqw(YdN p)=before_mark Yqw p.
Proof.
unfold YdN.
induction p;cbn[expansion_first before_mark Yhe Yqw];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn[before_mark Yqw];try(intro H;now rewrite IHp2).
destruct(bool_decide _);[reflexivity|intro H;now rewrite IHp2].
- destruct(bool_decide _);[discriminate|cbn[before_mark Yqw];intro H;now rewrite IHp].
Qed.

Lemma YiGv {F} op(h site:state 64 F)q:
(op=244 \/op=250) ->code h=Yi ->
reached(Yh(Yaz op))h q site ->Yqw q=true ->
exists z,evaluate(before_mark Yqw(YdN(Yh(Yaz op))),h)=(None,z) /\
Yx z=Yx site.
Proof.
intros Op C R Mark.
pose proof(sequence_spine_path _ _ expansion_closed _(expansion_path_checked op Op)h site q C R Mark)as Path.
rewrite YjLH;[exact(YfW _ _ _ _ _ Path)|destruct Op as[->| ->];reflexivity].
Qed.

Lemma YiGs {F} op(h site paid finish en:state 64 F)q:
(op=244 \/op=250) ->code h=Yi ->
reached(Yh(Yaz op))h(YaXL op)paid ->
reached(YaXL op)paid q site ->Yqw q=true ->
evaluate(before_mark Yqw(YaXL op),paid)=(None,finish) ->
Yx finish=Yx en ->
exists z,evaluate(before_mark Yqw(YdN(Yh(Yaz op))),h)=(None,z) /\
Yx z=Yx en.
Proof.
intros Op C R At Mark Run Data.
assert(Check:checked_sequence_spine Yqw Yduu(YaXL op)=true)
by(destruct Op as[->| ->];reflexivity).
pose proof(sequence_spine_path _ _ expansion_closed _ Check paid site q
(eq_trans(YlG _ _ _ _ R)C)At Mark)as Path.
destruct(YfW _ _ _ _ _ Path)as(z & Body & Eq).
rewrite Run in Body;injection Body as <-.
destruct(YiGv op h site q Op C(Yn _ _ _ _ _ _ R At)Mark)as(t & E & D).
exists t;exact(conj E(eq_trans D(eq_trans(eq_sym Eq)Data))).
Qed.
End QbzG.

Module QbTe.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbKa QbzG Qci Qdr QjN Qwn QT QU QhS Qbu Qgx QrS Qa0 QaM QaMl Qa77 QJ Qac Qag Qa8 QN QahO.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YQq.
Definition YcD3 op:=YYg(op=?242) (after_access(Yh(Yaz op))).
Definition Y2F op:=match prefix_target Yqw YcuX(YcD3 op)with
| Some(Seq _ tail)=>tail | _=>panLang.Skip end.
Lemma YlBN op:op=241 \/op=242 ->
prefix_target Yqw YcuX(YcD3 op)=Some(Seq(discard "extend_memory"[YZ8])(Y2F op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem YlBM {F} op(s t:state 64 F)rv fee delta:
(op=241 \/op=242) ->code s=Yi ->
FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->
evaluate(YcD3 op,s)=(Some(panSem.Return rv),t) ->
exists caller en closed next last result,
reached(YcD3 op)s(Seq(discard "extend_memory"[YZ8])(Y2F op))caller /\
YAr YcuX s caller /\reached(YcD3 op)s YcX en /\
Ya en(strlit "expand_by")delta /\evaluate(YcX,en)=(Some(panSem.Return result),closed) /\
reached(YcD3 op)s(Y2F op)next /\Yx next=Yx closed /\
locals next=locals caller /\ evaluate(Y2F op,next)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\Yx caller=Yx en.
Proof.
intros Op C Qu Run.
destruct(YgP _ _ _ _(YlBN op Op)_ _ _ _ _(reached_root _ s)Run)as(caller & endc & Path & At & Slots & Site).
destruct(Yjy _ _ _ _ _ Path _ _ Site)as(z & Z & Exit);rewrite Run in Z;injection Z as <-.
destruct(Yp5 _ _ _ _ _ _ Site)as(vs & p & ls & rt & result & closed & Args & Look & Body & Rest).
pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots(strlit "x")ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:QJ.entry_call caller(strlit "extend_memory")[YZ8]p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[YZ8]=Some vs)in Args;unfold YZ8,Y6l in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Cc:code caller=Yi)by(now rewrite(YlG _ _ _ _ At)).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|reflexivity]]]]].
Qed.

Lemma YlBO {F} op(h site:state 64 F)q:
(op=241 \/op=242) ->code h=Yi ->
reached(Yh(Yaz op))h q site ->Yqw q=true ->
exists z,evaluate(before_mark Yqw(Yh(Yaz op)),h)=(None,z) /\
Yx z=Yx site.
Proof.
intros Op C R Mark.
assert(Check:checked_sequence_spine Yqw Yduu(Yh(Yaz op))=true)
by(destruct Op as[->| ->];vm_compute;reflexivity).
exact(YfW _ _ _ _ _(sequence_spine_path _ _ expansion_closed _ Check h site q C R Mark)).
Qed.
End QbTe.

Module QbKb.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qbe QyJ QcaB QR9 QbTe Qci Qadi Qxq QY QT Qap Qak Qbu QaE Qgx QaM Qao QJ Qa8 Qaa QN.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import ListNotations.


Fixpoint Ycay(p:prog 64):bool:=
negb(YbU p) && (sender_site p ||
match p with Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>Ycay q|_=>false end).

Lemma YdV9 {F} target(x:state 64 F)p h:
caller_path sender_site target x p h ->Ycay p=true ->
caller_path sender_site(before_mark YbU target)x(before_mark YbU p)h.
Proof.
intros Path;induction Path.
- intro;destruct target;try discriminate H;apply at_mark;exact H.
- cbn[Ycay];intro A;eapply after_dec;[reflexivity|exact H0|exact H1|apply IHPath;exact A].
- cbn[Ycay];rewrite H;intro A;apply andb_true_iff in A as[B A];apply negb_true_iff in B.
cbn[before_mark];rewrite B;eapply after_seq;[reflexivity|exact H0|apply IHPath;exact A].
- cbn[Ycay];rewrite H;intro A;eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|apply IHPath;exact A].
Qed.

Definition sender_binding op:=match Y2F op with
|Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Definition sender_args op:=match sender_binding op with
|DecCall _ _ _ args _=>args|_=>[]end.
Definition sender_body op:=match sender_binding op with
|DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YaDH:=panLang.Store(Yfl(strlit "ev")72)(panLang.Const(n2w 0)).
Lemma YdWb op:(op=241 \/op=242) ->
Y2F op=Dec(strlit "reservoir")One(Ya7(strlit "ev")72)
(Seq YaDH(sender_binding op)) /\
sender_binding op=DecCall(strlit "sender")One(strlit "get_account")(sender_args op)(sender_body op) /\
arithmetic_read_only(arithmetic_reader 12)(before_mark YbU(sender_body op))=true /\
checked_binding_spine sender_site Yalh(Yh(Yaz op))=true /\
Ycay(Yh(Yaz op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Lemma YdWa {F} target(u x:state 64 F)args q:
caller_path YbU target u(DecCall(strlit "sender")One(strlit "get_account")args q)x ->
exists b ls rt v z,QJ.entry_call x(strlit "get_account")args b ls rt /\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\
caller_path YbU target u q(set_var(strlit "sender")v(set_locals(locals x)z)).
Proof. intros P;inversion P;subst;[discriminate|do 5 eexists;split;[eassumption|split;eassumption]]. Qed.

Lemma Yk67 {F} target(u next:state 64 F)q ev(rec:word 64):
YG ev ->w2n rec+104<=w2n ev ->YD next ev ->
caller_path YbU target u
(Dec(strlit "reservoir")One(Ya7(strlit "ev")72)(Seq YaDH q))next ->
exists x,reached(Dec(strlit "reservoir")One(Ya7(strlit "ev")72)(Seq YaDH q))next q x /\
caller_path YbU target u q x /\Yj x ev 32=Yj next ev 32.
Proof.
intros Fr Gap Ev Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_ |- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YaDH,?st)=(None,?last) |- _=>
exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];
exact(YghW ev rec Fr Gap st last(Yfl(strlit "ev")72) (panLang.Const(n2w 0))None eq_refl Ev E Logic.I)
end.
Qed.

Definition YdWc {F} op(h:state 64 F)ev:Prop:=
forall site x args b ls rt val z,
caller_path sender_site site x(Yey op)h ->sender_site site=true ->
YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Yj z ev 32=Yj x ev 32.

Lemma YeE2 {F} op(h next u:state 64 F)ev(rec:word 64)target:
(op=241 \/op=242) ->code h=Yi ->YG ev ->w2n rec+104<=w2n ev ->
YdWc op h ev ->
reached(Yh(Yaz op))h(Y2F op)next ->
YD next ev ->caller_path YbU target u(Y2F op)next ->
Yj u ev 32=Yj next ev 32.
Proof.
intros Op C Fr Gap Keep R Ev Path.
destruct(YdWb op Op)as(Layout & Bind & Pure & Check & First).
rewrite Layout in R,Path.
destruct(Yk67 _ _ _ _ _ _ Fr Gap Ev Path)as(x & Site & Tail & Len).
pose proof(Yn _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(YdV9 _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YdWa _ _ _ _ _ Tail)as(b & ls & rt & val & z & Entry & Run & After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run)as Same.
destruct(YfW _ _ _ _ _ After)as(y & Eval & Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(YlG _ _ _ _ At)C)).
pose proof(Ydf _(YbP 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
rewrite <-Len,<-Same;unfold Yj;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End QbKb.

Module QcHw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbu Qxq QaMl.
Open Scope N_scope.
Fixpoint expansion_before_funds(p:prog 64):bool:=
if YbU p then false else
if Yqw p then true else
match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_before_funds b|_=>false end.

Lemma YePy p:expansion_before_funds p=true ->
before_mark Yqw(before_mark YbU p)=before_mark Yqw p.
Proof.
induction p;cbn[expansion_before_funds before_mark YbU Yqw];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn[before_mark Yqw];try(intro H;now rewrite IHp2).
all: repeat match goal with |- context[if ?b then _ else _] =>destruct b;cbn[before_mark Yqw];try discriminate end;
first[reflexivity|intro H;now rewrite IHp2].
- intro H;now rewrite IHp.
Qed.
End QcHw.

Module QcHx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qd6 Qbe Qh1 Qaa3 QDj QaDU QPb QKJ Qaqy QaHz QR9 QWK QaAo Qxq Qxl QY QT Qnv Qel QcK QZ Qap QbV Qbu QbQ QhE QTs QFp Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab Q3J Qao QJ Qbv Qag QbA Qj6 QN Qam Qaw.
Import QcaB Q6R Qkb Qa7 QaMl.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ykc o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Hand:Yen ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\Yab x ev /\Y7 x).
Local Abbreviation Inv:=(fun x=>Live x /\Yj x ev 32=Yj o ev 32).

Lemma YePu(e y:state 64 F)f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydv YdDA f=true \/f=strlit "is_account_alive") ->YJ site f args ->
YcC(before_mark YbU(Yh f0))e Inv site f args) ->
Inv e ->evaluate(before_mark Yqw(before_mark YbU(Yh f0)),e)=(r,y) ->YaU r ->Inv y.
Proof.
intros Kind M Writers.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg & Cell) & Px) & Bf & Ga).
assert(H:Yk5 x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YTG o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YoX;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }

assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base & W);split;[exact(T x z E D B Base)|].
unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact W. }

set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")||bool_decide(f=strlit "u256_is_zero")).
refine(YghV o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ r extra _ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros q f args Name Call x p ls rt r0 z At Full En Body Flow.
destruct(YgN Yqw _ _ _ _ _ _ _ _(reached_root _ e)At Call)as(site & R & Here).
destruct Name as[Wr|Ext].
+ exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z R Full En Body Flow).
+ unfold extra in Ext;rewrite !orb_true_iff in Ext;destruct Ext as[[A|C]|Z].
* apply bool_decide_spec in A;exact(Writers site f args(or_intror A)Here x p ls rt r0 z R Full En Body Flow).
* apply bool_decide_spec in C;subst f;destruct Full as(Ix & W);split.
{ exact(Yby2 o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z R Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M R)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & Fw).
pose proof(YF7(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
rewrite <-W;unfold Yj;apply Keep;intros j J Eq.
apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
* apply bool_decide_spec in Z;subst f.
exact(reader_invocation _ e Inv(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)T0 M site args Here x p ls rt r0 z R Full En Body Flow).
Qed.
End Prefix.
End QcHx.

Module QcHy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QyJ QaeS Qcaz Qaf6 QWp QarQ Q6R Qbrt QSD QaeR Qalb QaaU QKJ Q8M QPW QaAU QaZ6 QUK QWK Qvg Qas Qxq QY QT Qkb QXl QGP Qb8 Qan Qap QbV Qbu QaE Qgx QbQ Qaj QaD Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa QN QG Qy8 Qam Qact Qaw Qa7.
Import QcHv QbKb QR9 Qkg Qci Qbg Qbv QjR.
Import QcHw QaV QZ QcaB QcHx QaMl.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yj3B input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(before_mark YbU(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->Yxz s ev msg bs ->(Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec) /\YdWc op h ev /\
(forall z,evaluate(before_mark Yqw(Yh f0),h)=(None,z) ->
YD z ev /\Yj z ev 32=Yj h ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YbvJ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YcnP input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Fr Gap)as Lookup.
assert(Ev:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Yj2a s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(High32:scratchStart<=w2n(ev+n2w 32)%w).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo.
pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Step:forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
forall x p ls rt v z,reached(before_mark YbU(Yh f0))h site x ->
Live ev rec a x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yaf v ->
Live ev rec a z /\record_words x z rec /\(f<>strlit "extend_memory" ->Yj z ev 32=Yj x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

enough(Live ev rec a z /\record_words x z rec /\Yj z ev 32=Yj x ev 32)as(J0 & J1 & J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymf in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(before_mark YbU(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\Yj z' ev 32=Yj y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|Other].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
exact(conj Lz(conj W Len)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(YaHw op h x site args Op Mh Visit Here _).
destruct(wmark(Ygx op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(Ya4C op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
destruct Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split;[|exact(conj(YPK x z ev rec(proj1(proj2 Wa))Gap High)(High _ High32))].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark YbU(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(YZ4 en z val(fun y=>Live ev rec a y /\record_words x y rec /\Yj y ev 32=Yj x ev 32)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E Dom B(Lu & Ru & Len);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split;[intros i I|];unfold Yj;rewrite(f_equal fst E:memory y=memory u);[exact(Ru i I)|exact Len].
* intros u y Fresh(Lu & Ru & Len);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
split;[|exact(eq_trans(Hi _ High32)Len)];exact(YpK x u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp).
exact(conj Ly Kp).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz Kp). }
assert(Writers:forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->sender_site site=true) ->
YcC(before_mark YbU(Yh f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit(I0 & Rx)Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz & W & _).
exact(conj Lz(YpK s x z rec Rx W)). }
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split.
- exact(Ya68 s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h pre f0 r Kind Mh Writers InitH Run Flow).
- split.
2:{ intros z Exec.
assert(Cut:before_mark Yqw(before_mark YbU(Yh f0))=
before_mark Yqw(Yh f0))by(apply YePy;destruct Kind as[->| ->];vm_compute;reflexivity).
rewrite <-Cut in Exec.
assert(Init32:Yj h ev 32=Yj s ev 32)by(unfold Yj;now rewrite(f_equal memory H:memory h=memory s)).
rewrite Init32.
unshelve epose proof(YePu s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h z f0 None Kind Mh _
(conj(proj1 InitH)Init32)Exec Logic.I)as(Iz & Len).
- intros site f args Name Here x p ls rt v y At(I0 & Lx)Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\
(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply Ymf in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|];
(split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne & Ng & F).
destruct(Step site f args F Here ltac:(tauto)x p ls rt v y At I0 Enter Body Good)as(Ly & _ & L).
exact(conj Ly(eq_trans(L Ne)Lx)).
- exact(conj(proj1(proj1(proj1(proj2(proj1(proj1 Iz))))))Len). }
intros site x args p ls rt val z Path Mark Here Enter Body.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YfW _ _ _ _ _ Path)as(y & Exec & Eq).
destruct(YePp s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h y f0 None sender_site
Kind Mh(or_introl eq_refl)Writers InitH Exec Logic.I)as(Iy & _).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x
Fr Gap Cls Before After(eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(YP _ _ _ _ Exec Mh))))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Iy)as Ix.
exact(proj2(proj2(Accounts Cls Cell site _ args x p ls rt val z(or_introl eq_refl)Here At Ix Enter Body(fun _=>Mark)))).
Qed.
End Loss.
End QcHy.

Module QbGO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe QdP QG2 QY QT QU Q3M QTA QLv QFp QaC Qd9 QJ Qac Qag QN Qln.
Import Q8v Qob QeT QmJ QaYT.
Open Scope N_scope.

Local Opaque evaluate Yi.
Lemma Yg0w {F} root(start s t:state 64 F)key name tail a b c d:
code s=Yi ->
reached root start(DecCall key One(strlit "sat_word")[Var Local name]tail)s ->
FLOOKUP(locals s)name=Some(YiK a b c d) ->
evaluate(DecCall key One(strlit "sat_word")[Var Local name]tail,s)=(None,t) ->
exists en last,reached root start tail en /\Yx en=Yx s /\
code en=Yi /\evaluate(tail,en)=(None,last) /\
t=YcP s last key /\locals en=locals s |+ (key,ValWord(Yhb a b c d)).
Proof.
intros C At V Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,_))as[[r|]u]eqn:H8;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(tail,_))as[r last]eqn:Rq;injection Run as <- <-.
do 2 eexists;split;[eapply reached_child;[exact At|eapply continuation_run;[exists vs;exact(conj Args(conj L Tick))|exact H8|exact S|exact T]]|].
cbn[extra.OPT_MMAP eval]in Args;rewrite V in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YgM)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of H8 with evaluate(_,?st)=_=>pose proof(Yalb st u a b c d _ eq_refl H8)as Result;
pose proof(@Yf6 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yh guestFn_sat_word)ltac:(vm_compute;reflexivity)st u _ C H8)as Data end.
refine(conj Data(conj(eq_trans(evaluate_code_invariant _ _ _ _ H8)C)(conj Rq(conj eq_refl _)))).
cbn[set_var set_locals locals];now rewrite Result.
Qed.

Lemma YlBZ {F} pay(s:state 64 F)vs pc ls rt off size:
(pay=cc_pay \/pay=Yum) ->Ya s(strlit "os")off ->Ya s(strlit "osz")size ->
extra.OPT_MMAP(eval s)(call_args(dc_q(dc_q(dc_q(dc_q pay)))))=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(pc,(ls,rt)) ->
pc=Yh guestFn_generic_call /\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply YcPF;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply YcPF;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold YbHr in Types.
repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_ |- _=>inversion H;clear H;subst end.
injection Look as <- <- <-;split;[reflexivity|exact(conj A B)].
Qed.

Lemma Yj4u {F} pay root(start u m:state 64 F)ev a b c d i j k l:
(pay=cc_pay \/ pay=Yum) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->
FLOOKUP(locals u)(strlit "out_start")=Some(YiK a b c d) ->
FLOOKUP(locals u)(strlit "out_size")=Some(YiK i j k l) ->
(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=
w2n(theWord(Yj u ev 32))) ->
exists en flag mid,reached root start(Yh guestFn_generic_call)en /\Yx en=Yx u /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\YDt u en /\Y8o en ev.
Proof.
intros Pay C R Run O Z Fits.
assert(Sh:Yb53 pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1 & E2 & E3 & E4 & E5).
rewrite E1 in R,Run;destruct(YaKE _ _ _ _ _ _ _ _ C R Run)as(e1 & l1 & R1 & M1 & C1 & Run1 & -> & Slots1).
rewrite E2 in R1,Run1;destruct(YaKE _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2 & l2 & R2 & M2 & C2 & Run2 & -> & Slots2).
assert(S3:dc_q(dc_q pay)=DecCall(strlit "os")One(strlit "sat_word")[Var Local(strlit "out_start")](dc_q(dc_q(dc_q pay))))by(destruct Pay as[->| ->];reflexivity).
assert(S4:dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")One(strlit "sat_word")[Var Local(strlit "out_size")](dc_q(dc_q(dc_q(dc_q pay)))))by(destruct Pay as[->| ->];reflexivity).
rewrite S3 in R2,Run2.
destruct(Yg0w _ _ _ _ _ _ _ a b c d C2 R2 ltac:(rewrite Slots2,Slots1 by discriminate;exact O)Run2)
as(e3 & l3 & R3 & M3 & C3 & Run3 & -> & L3).
rewrite S4 in R3,Run3.
destruct(Yg0w _ _ _ _ _ _ _ i j k l C3 R3 ltac:(rewrite L3,FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Z)Run3)
as(e4 & l4 & R4 & M4 & C4 & Run4 & -> & L4).
rewrite E5 in R4,Run4.
destruct(YaLZ _ _ _ e4 l4 Run4)as(p & ls & rt & flag & mid & Entry & Body & ->).
pose proof Entry as(vs & Args & Look & _);rewrite C4 in Look.
assert(Os:Ya e4(strlit "os")(Yhb a b c d))by(unfold Ya;rewrite L4,L3,!FLOOKUP_UPDATE;reflexivity).
assert(Oz:Ya e4(strlit "osz")(Yhb i j k l))by(unfold Ya;rewrite L4,FLOOKUP_UPDATE;reflexivity).
destruct(YlBZ pay e4 vs p ls rt _ _ Pay Os Oz Args Look)as(-> & Off & Size).
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx e4=Yx u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ split.
{ pose proof Entry as(vs' & Eval & L & _);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in *.
assert(A3:List.nth_error args 3=Some YRW \/List.nth_error args 3=Some to_target)
by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(YcRP _ _ _ _ _ _ A3 A4 Eval L)as(sender & recipient & From & To & LocalTo & Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite L4,L3,!FLOOKUP_UPDATE in LocalTo;rewrite Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yj;rewrite <-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite L4,L3,!FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Mm. }
eexists _,_;refine(conj Off(conj Size _)).
rewrite M3,M2,M1 in M4.
change(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=w2n(theWord(Yj e4 ev 32))).
unfold Yj;rewrite(f_equal fst M4:memory e4=memory u);exact Fits.
}

rewrite !YbJg by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.

Definition Ya67 {F}(u:state 64 F)ev:Prop:=
exists a b c d i j k l,
FLOOKUP(locals u)(strlit "out_start")=Some(YiK a b c d) /\
FLOOKUP(locals u)(strlit "out_size")=Some(YiK i j k l) /\
(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=
w2n(theWord(Yj u ev 32))).

 
Lemma YgAF {F} pay root(start u m:state 64 F)ev:
(pay=cc_pay \/ pay=Yum) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->
exists en flag mid,reached root start(Yh guestFn_generic_call)en /\Yx en=Yx u /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\YDt u en /\
(Ya67 u ev ->Y8o en ev).
Proof.
intros Pay C R Run;destruct(classic(Ya67 u ev))as[(a & b & c & d & i & j & k & l & O & Z & Fits)|Bad].
- destruct(Yj4u pay root start u m ev a b c d i j k l Pay C R Run O Z Fits)
as(en & flag & mid & A & B & G & D & E & H & Fout).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun _=>Fout))))))).
- destruct(YbLI pay root start u m Pay C R Run)as(en & flag & mid & A & B & G & D & E & H).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun X=>False_rect _(Bad X)))))))).
Qed.
End QbGO.

Module QciR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbKa QmJ QY QT QbF3 Qabx Qap QaE Qhw QbGN QaM QQ QacB QeT Qat QctX Qbc5 Qa77 QaQZ QJ Qac Qag Qob QN QeK.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YQq.
Definition YcD8 cc key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2")
[Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")]
(DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](YYg cc tail)).
Theorem YlBT {F} cc(s t:state 64 F)ev gas cur key tail rv:
mapped s ->YG ev ->YD s ev ->Yj s ev 64=panSem.Word gas ->w2n gas<=200000000 ->
Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(YcD8 cc key tail,s)=(Some(panSem.Return rv),t) ->
exists a b c d i j k l fee delta(u last:state 64 F),
FLOOKUP(locals s)(strlit "out_start")=Some(YiK a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(YiK i j k l) /\
reached(YcD8 cc key tail)s(YYg cc tail)u /\
FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(YYg cc tail,u)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\YAr[strlit "out_start";strlit "out_size"]s u /\ Yx u=Yx s /\
w2n fee<=w2n gas /\w2n delta<274877906944 /\
(Qbc5.YSc(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & value & z & q & Args & L & Body & Tail & End).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YcD8 cc key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",YgM);(strlit "n1",YgM);(strlit "s2",YgM);(strlit "n2",YgM)],(Y5t,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Types in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(a & b & c & d & ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,YgM)=shape_of ?v |- _=>destruct(YH2 v(eq_sym H))as(i & j & k & l & ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(Ycw9 entry z value C Body)as(f & delta & -> & Limit).
pose proof(YciT entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args & prog & form & sh & w & warm & last & Arg & Look & Call & Region & Back).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YaEU st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YD u ev)by(unfold YD;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yj u ev 64=panSem.Word gas)by(unfold Yj;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygzr cc u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin & Paid).
assert(Slots:YAr[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(Qbc5.YSc(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(YePs entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(YeCE entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End QciR.

Module QciS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbKa QciR QboA QmJ QY QT Qap QaE Qgx Qhj QaM QQ QjR Qat Qid Qab Qbc5 Qa77 QJ Qac Qag Qa8 Qaa Qob QN QTa Qb3B QaX QahO Qhz Qy8 QeK Qav.
Open Scope N_scope.

Import Parameters SourceSemantics.

Import string.
Import mlstring.
Import Ast.

Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YQq.
Definition YcKw:=match YnY 241 with
|Dec _ _ _(DecCall _ _ _ _(Seq guard _))=>guard
|_=>panLang.Skip end.
Definition YhTM:=match YnY 242 with
|Dec _ _ _(Dec _ _ e _)=>e
|_=>panLang.Const(n2w 0)end.
Definition paid_quote op:=YcD8(op=?242) (Ygx op)
(after_access(Yh(Yaz op))).
Definition YcIL op:=
if(op=?242)then Dec(strlit "to")One YhTM(paid_quote op)
else DecCall(strlit "vz")One(strlit "u256_is_zero")[YG4 "value"]
(Seq YcKw(paid_quote op)).
Example paid_quote_scan op:op=241 \/op=242 ->
scan_message_operands 8(Yh(Yaz op))=
(Dec(strlit "msg")One(Yf3 112)(YcIL op),7).
Proof. intros[->| ->];reflexivity. Qed.

Lemma YhI6 {F} op root(start s t:state 64 F)rv:
code s=Yi ->reached root start(YcIL op)s ->
evaluate(YcIL op,s)=(Some(panSem.Return rv),t) ->
exists u last,reached root start(paid_quote op)u /\
evaluate(paid_quote op,u)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\Yx u=Yx s.
Proof.
intros C At Run;unfold YcIL in At,Run;destruct(op=?242).
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & Body & ->).
destruct(Qid.YPI _ _ _ Read)as([w] & ->).
exists(set_var(strlit "to")(ValWord w)s),z.
exact(conj(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Read eq_refl))(conj Body(conj eq_refl eq_refl))).
- destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Body & Tail & End).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mid At Run Args L Body)as Guard.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@Yf6 F(fun _=>false)
ltac:(intros f Bad;discriminate Bad)(Yh guestFn_u256_is_zero)eq_refl st mid _ C Body)as D end.
destruct(Ydl _ _ _ _ _(Qhj.YK8(fun _=>false)(fun _=>False)
ltac:(intros e H;discriminate H)YcKw eq_refl)Tail)as(u & Step & Next).
exists u,last;refine(conj(reached_child _ _ _ _ _ _ Guard(seq_right_run _ _ _ _ Step))(conj Next(conj _ _))).
+ rewrite End;reflexivity.
+ exact(eq_trans(@Yf6 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)
YcKw eq_refl(set_var(strlit "vz")v(set_locals(locals s)mid))u _(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Step)D).
Qed.

Theorem YkQF {F} op(s t:state 64 F)ev gas cur rv:
(op=241 \/op=242) ->mapped s ->YG ev ->YD s ev ->Yj s ev 64=panSem.Word gas ->
w2n gas<=200000000 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
let prog:=Yh(Yaz op)in let tail:=after_access prog in
exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,
reached prog s(paid_quote op)at_quote /\
FLOOKUP(locals at_quote)(strlit "out_start")=Some(YiK a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(YiK i j k l) /\
reached prog s(YYg(op=?242)tail)at_payment /\
FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(YYg(op=?242)tail,at_payment)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\YAr[strlit "out_start";strlit "out_size"]at_quote at_payment /\ YD at_payment ev /\ Yj at_payment ev 32=panSem.Word cur /\
w2n fee<=w2n gas /\w2n delta<274877906944 /\
(Qbc5.YSc(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(Yg2m 8 prog prog s s t ev rv _ 7(paid_quote_scan op Op)M Fr Ev(reached_root _ s)Run)as(v & e & Reach & Body & Eouter & Globals & Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg & z & Read & Exec & DeclEnd).
destruct(Qid.YPI _ _ _ Read)as([w] & ->).
set(msgst:=set_var(strlit "msg")(ValWord w)v)in *.
assert(Entry:reached prog s(YcIL op)msgst)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
destruct(YhI6 op prog s msgst z rv(eq_trans(YlG _ _ _ _ Entry)(proj1 M))Entry Exec)
as(u & fin & At & QuoteRun & Close & U).
assert(Eu:YD u ev)by(unfold YD;rewrite(f_equal snd U:globals u=globals v),Globals;exact Ev).
assert(Keep:forall i,List.In i[32;64] ->Yj u ev i=Yj s ev i).
{ intros i[<-|[<-|[]]];unfold Yj;rewrite(f_equal fst U:memory u=memory v);apply Cells;lia. }
destruct(YlBT(op=?242)u fin ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al QuoteRun)
as(a & b & c & d & i & j & k & l & fee & delta & paid & last & Off & Size & Visit & Quote & Payment & Equote & Slots & Data & Fee & Delta & Capped & Extent).
assert(Lp:Yj paid ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YD paid ev)by(unfold YD;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yl t=Yl last)by(rewrite Eouter,DeclEnd;exact(eq_trans Close Equote)).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj(Yn _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent))))))))))))).
Qed.
End QciS.

Module QciT.
Import Qac.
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
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QbTd QaQZ QaB QaJ Qak Qcf.
Import QbGN QbX9 QahO Qhw QbF3 QacB Qabx Qgx Qy8 QaM Qbp Ql4.
Import QbON QWy Qci Qbu QJ QOU Qa2 QbV Qbw ProtectedGlobal Qjb QXc Qaa Qab Qce Qah QcK Qa7.
Import Qb3B QTa QjR.
Definition YeTa op:=Dec(strlit "msg")One(Yf3 112)
(YavX(Ygx op)(after_access(Yh(Yaz op)))).
Example scanned_to_quote op:op=244 \/op=250 ->
scan_message_operands 8(Yh(Yaz op))=(YeTa op,6).
Proof. intros[->| ->];reflexivity. Qed.
Theorem YkP7 {F} op(s t:state 64 F)ev gas cur rv:
(op=244 \/op=250) ->mapped s ->YG ev ->YD s ev ->Yj s ev 64=panSem.Word gas ->
w2n gas<=200000000 ->Yj s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
let prog:=Yh(Yaz op)in let tail:=after_access prog in
exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,
reached prog s(YavX(Ygx op)tail)at_quote /\
FLOOKUP(locals at_quote)(strlit "out_start")=Some(YiK a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(YiK i j k l) /\
reached prog s(Y0z tail)at_payment /\
FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y0z tail,at_payment)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\YAr[strlit "out_start";strlit "out_size"]at_quote at_payment /\ YD at_payment ev /\ Yj at_payment ev 32=panSem.Word cur /\
w2n fee+100<=w2n gas /\w2n delta<274877906944 /\
(Qbc5.YSc(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\
(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(Yg2m 8 prog prog s s t ev rv(YeTa op)6(scanned_to_quote op Op)M Fr Ev(reached_root _ s)Run)as(v & e & Reach & Body & Eouter & Globals & Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg & z & Read & Exec & DeclEnd).
destruct(Qid.YPI _ _ _ Read)as([w] & ->).
set(u:=set_var(strlit "msg")(ValWord w)v)in *.
assert(At:reached prog s(YavX(Ygx op)tail)u)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
assert(Eu:YD u ev)by(unfold YD;change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev));now rewrite Globals).
assert(Keep:forall i,List.In i[32;64] ->Yj u ev i=Yj s ev i)by(intros i[<-|[<-|[]]];apply Cells;lia).
destruct(Yj3o u z ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al Exec)
as(a & b & c & d & i & j & k & l & fee & delta & paid & last & Off & Size & Visit & Quote & Payment & Equote & Slots & Data & Fee & Delta & Capped & Extent).
assert(Lp:Yj paid ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YD paid ev)by(unfold YD;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yl t=Yl last)by(rewrite Eouter,DeclEnd;exact Equote).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj(Yn _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent))))))))))))).
Qed.
End QciT.

Module QbYa.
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
Import Qp4 QafL.
Local Opaque Yi evaluate.
Import QqL QbbX Qa34 Qag QY QaE Qap QcZ Qbq QaF Qhz.
Import Qa77 Qob QmJ QeT QJw.
Local Opaque YQq.
Import QbTd QaQZ QaB QaJ Qak Qcf.
Import QbGN QbX9 QahO Qhw QbF3 QacB Qabx Qgx Qy8 QaM Qbp Ql4.
Import QbON QWy Qci Qbu QJ QOU Qa2 QbV Qbw ProtectedGlobal Qjb QXc Qaa Qab Qce Qah QcK Qa7.
Import Qb3B QTa QjR.
Import QciT Qb3C QrS Qgg Qb2b QhS Qdr Qwn Qa8.
Import QaMl QTA QO9 QkZ.
Import QCS Qbe QhY QaF Qaf Qat QCx Qcv Qao Qam.
Definition price_prefix op:=before_mark Yqw(YaXL op).
Definition price_leaf(p:prog 64):=arithmetic_read_only(fun _=>false)p ||
match p with Store a e=>YuS[184]a e|_=>false end.










Definition length_at {F}(s:state 64 F)ev cur:=YD s ev /\Yj s ev 32=panSem.Word cur.
Lemma YdDw {F}(s t:state 64 F)ev cur:Yx t=Yx s ->length_at s ev cur ->length_at t ev cur.
Proof. unfold length_at,YD,Yj;intros E;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);auto. Qed.
End QbYa.

Module QduL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy QciS QbTe QmJ QY QT Qah QhS Qce Qap Qbu QaE Qgx QbQ QQ Qab QaMl QbYa QJ Qac QbA Qb3C Qa8 Qaa Qob QN Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.

Lemma Yj30 {F} op(s t:state 64 F)ev rv:
(op=241 \/op=242) ->mapped s ->YG ev ->YD s ev ->
Yab s ev ->Y7 s ->YdU s ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
(forall z,evaluate(before_mark Yqw(Yh(Yaz op)),s)=(None,z) ->
YD z ev /\Yj z ev 32=Yj s ev 32) ->
exists next last a b c d i j k l,
reached(Yh(Yaz op))s(Y2F op)next /\
evaluate(Y2F op,next)=(Some(panSem.Return rv),last) /\
Yl t=Yl last /\YD next ev /\
FLOOKUP(locals next)(strlit "out_start")=Some(YiK a b c d) /\
FLOOKUP(locals next)(strlit "out_size")=Some(YiK i j k l) /\
(Yhb i j k l=n2w 0 \/w2n(Yhb a b c d)+w2n(Yhb i j k l)<=
w2n(theWord(Yj next ev 32))).
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch.
destruct(Yub s ev Buf Arena(Range ev Ev))as(Len & Gas & Cap & Al & Roof).
set(cur:=Y8(memory s)ev 32)in *.
set(gas:=Y8(memory s)ev 64)in *.
destruct(YkQF op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)
as(q & paid & endc & a & b & c & d & i & j & k & l & fee & delta & At & Off & Size & Pay & X & Body & OuterExit & Args & Ep & Lp & Fee & Limit & Capped & Fits).
destruct(YlBM op paid endc rv fee delta Op(eq_trans(YlG _ _ _ _ Pay)(proj1 M))X Body)
as(site & en & closed & next & last & result & Site & Slots & Visit & Arg & Expand & After & Data & Loc & Tail & InnerExit & Snapshot).
pose proof(Yn _ _ _ _ _ _ Pay Visit)as Reach.
destruct(YlBO op s site _ Op(proj1 M) (Yn _ _ _ _ _ _ Pay Site)eq_refl)as(z & Cut & Before).
pose proof(eq_trans Before Snapshot)as View.
destruct(Watch z Cut)as(A & Cell).
destruct(YdDw z en ev cur(eq_sym View)(conj A(eq_trans Cell Len)))as(Active & L).
assert(Length:Yj next ev 32=panSem.Word(cur+delta)%w).
{ unfold Yj;rewrite(f_equal fst Data:memory next=memory closed).
exact(Ye1v en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active L Arg Expand). }
assert(Enext:YD next ev).
{ unfold YD;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yao _ _(proj1 active_writer_table)(YcX,en) (eq_trans(YlG _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(YiK a b c d)).
{ rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(YiK i j k l)).
{ rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size. }
pose proof(Yn _ _ _ _ _ _ Pay After)as Later.
exists next,last,a,b,c,d,i,j,k,l.
refine(conj Later(conj Tail(conj(eq_trans OuterExit InnerExit)(conj Enext(conj O0(conj Z0 _)))))).
rewrite Length;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End QduL.

Module QcaC.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qbz QbB Qax QN QT Q0w Qbi.
Import words.
Import QaMl Qbu Qci Qact QbV Qaa Qa8 Qgx QkZ Qbp Qag.
Local Opaque evaluate Yi guestAst.
Import QbzG QbTe QbGO Qxq QaFA QmJ QaE Qob Qac.
Import QduL QQ Qap QbQ Qaw BBCopy QY.
Open Scope N_scope.
Import ListNotations.

Definition YiUa:=Eval vm_compute in grow_bad YbU[]20.
Definition Yf2H f:=negb(Ydv YiUa f).
Example funds_closed:forallb(YaE YbU Yf2H)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yj6H {F} mark keys p target q(s u:state 64 F):
caller_path mark q u p s ->prefix_target mark keys p=Some target ->q=target.
Proof.
intros Path;induction Path.
{ destruct q;cbn[prefix_target];rewrite H;congruence. }
all:cbn[prefix_target];rewrite H.
all:match goal with |-context[if ?c then _ else _]=>destruct c;try discriminate;auto end.
Qed.

Lemma Yj2n {F} op(h next last u:state 64 F)target rv:
(op=241 \/op=242) ->code h=Yi ->
reached(Yh(Yaz op))h(Y2F op)next ->
evaluate(Y2F op,next)=(Some(panSem.Return rv),last) ->
caller_path YbU target u(Yh(Yaz op))h ->
YAr[strlit "out_start";strlit "out_size"]next u /\
caller_path YbU target u(Y2F op)next.
Proof.
intros Op C R Run Path.
set(keys:=[strlit "out_start";strlit "out_size"]).
assert(Check:checked_sequence_spine YbU Yf2H(Yh(Yaz op))=true)
by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Cut:exists q,prefix_target YbU[] (Yh(Yaz op))=Some q /\
prefix_target YbU keys(Y2F op)=Some q)
by(destruct Op as[->| ->];eexists;split;reflexivity).
destruct Cut as(q & A & B).
pose proof(Yj6H _ _ _ _ _ _ _ Path A)as ->.
destruct(YgP _ _ _ _ B _ _ _ _ _ R Run)as(x & z & P & At & Slots & E).
assert(Mark:YbU q=true)by(clear - P;induction P;auto).
pose proof(sequence_spine_path _ _ funds_closed _ Check h x q C At Mark)as P0.
rewrite(YY8 _ _ _ _ _ _ Path P0);auto.
Qed.

Lemma YePA {F} op(s t u:state 64 F)ev rv target:
(op=241 \/op=242) ->mapped s ->YG ev ->YD s ev ->
Yab s ev ->Y7 s ->YdU s ->
evaluate(Yh(Yaz op),s)=(Some(panSem.Return rv),t) ->
(forall z,evaluate(before_mark Yqw(Yh(Yaz op)),s)=(None,z) ->
YD z ev /\Yj z ev 32=Yj s ev 32) ->
caller_path YbU target u(Yh(Yaz op))s ->
(forall next,reached(Yh(Yaz op))s(Y2F op)next ->
YD next ev ->caller_path YbU target u(Y2F op)next ->
Yj u ev 32=Yj next ev 32) ->
Ya67 u ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch Path After.
destruct(Yj30 op s t ev rv Op M Fr Ev Buf Arena Range Run Watch)
as(next & last & a & b & c & d & i & j & k & l & Reach & Tail & Exit & Active & Off & Size & Fits).
destruct(Yj2n op s next last u target rv Op(proj1 M)Reach Tail Path)as(Slots & At).
exists a,b,c,d,i,j,k,l;rewrite(After next Reach Active At).
rewrite(Slots(strlit "out_start")ltac:(cbn;auto)),(Slots(strlit "out_size")ltac:(cbn;auto));auto.
Qed.
End QcaC.

Module QbKc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QyJ QaeS Qcaz Qaf6 QWp QarQ Q6R Qbrt QSD QaeR Qalb QaaU QKJ Q8M QPW QaAU QaZ6 QUK QWK Qvg Qas Qxq QY QT Qkb QXl QGP Qb8 Qan Qap QbV Qbu QaE Qgx QbQ Qaj QaD Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa QN QG Qy8 Qam Qact Qaw Qa7.
Import Qbv QZ QaV.
Import QLy QUu.
Import Qaxv.
Import Qp1 QjR QahJ Qer Qxl QbA QaPg Qbih QaM Qadi Qci QbX8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).



Definition early:=before_mark account_mark(creation_prefix false).
Definition Yep3 f:=(Yx1 f &&negb(Ydv YhZ f)) ||Yacu f ||
bool_decide(f=strlit "extend_memory").
Lemma YiyW:Yj7 YqI(effect_function Yep3 5)early=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yiy1(start h pre:S)r ev rec:
code start=Yi ->
reached QG.entry_call start
(Yh guestFn_op_create)h ->
mapped h ->Yl h=Yl s ->
evaluate(early,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Init Seed.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(YdmK s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h pre _ _(fun _=>false)
_ r YiyW _ Mh _ _ InitH Run Flow).
- intros f B;unfold Yep3 in B;rewrite !orb_true_iff in B.
destruct B as[[Core|Rd]|Ex].
+ left;apply andb_true_iff in Core;exact(proj1 Core).
+ right;left;unfold Yacu in Rd;rewrite !orb_true_iff in Rd.
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity.
+ apply bool_decide_spec in Ex;subst f;left;reflexivity.
- intros site f args B[W|W]Here x p ls rt v z Visit(I0 & Rx)Enter Body Good;[|discriminate W].
assert(Ex:f=strlit "extend_memory").
{ unfold Yep3 in B;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R];[|now apply bool_decide_spec in R].
unfold Yacu in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W. }
subst f.
destruct(YgN account_mark _ _ _ _ _ _ _ _(reached_root(creation_prefix false)h)Visit Here)as(local & Reach & Call).
{ destruct(YgN YiY _ _ _ _ _ _ _ _ Hit Reach Call)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(YpK s x z rec Rx);exact(Y1T start x z site' ev rec args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

- intros q Sp Off;congruence.
Qed.

Lemma YbBH(start h x:S)ev rec site args:
code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->
mapped h ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->reached(creation_prefix false)h site x ->YJ site(strlit "get_account")args ->
Yj x ev 112=Yj s ev 112.
Proof.
intros Cs R M E B A Buf Ga Fr Gap Stack Init Seed At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(binding_spine_path account_mark YbBA YVq _(proj1 Ydgn)h x site(proj1 M)At Site)as Path.
destruct(YfW _ _ _ _ _ Path)as(t & Run & Same).
pose proof(Yiy1 start h t None ev rec Cs R M E Run Logic.I B A Buf Ga Fr Gap Stack Init Seed)as((((_ & _ & _ & Slot) & _) & _) & _).
unfold Yj;rewrite <-(f_equal fst Same:memory t=memory x);exact Slot.
Qed.
End Loss.
End QbKc.

Module QduM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QDj QbGM QbJ8 QJ3 Qaf6 QWp QarQ QSD QKJ Qbua QR9 QUK Qvg Qas Qxq QT QU Qkb Qan QZ Qap Qbu QaE Qgx Qaj Qnl QaD Qhk QhE Qkl QQ Qa6 Qab Qai Qao QJ Qac Qaa QN QG Qam Qaw Qae.
Import QY.
Import QbX8 QLy QUu.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem Yic7 input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yl h=Yl s ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Yxz s ev msg bs ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
forall site args x p ls rt val z,YJ site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->
QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec a z /\record_words x z rec /\Yj z ev 32=Yj x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\YcL bs addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(Yic8 h x ev bs site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YcWI s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX))))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YiY _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:YdQ en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+ exact(Yasl input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+ exact(Ydxy input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End QduM.

Module QduN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QaeS Qcaz Qaf6 QWp QarQ Q6R Qbrt QSD QaeR Qalb QaaU QKJ Q8M QPW QaAU QaZ6 QUK QWK Qvg Qas Qxq QY QT Qkb QXl QGP Qb8 Qan Qap QbV Qbu QaE Qgx QbQ Qaj QaD Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa QN QG Qy8 Qam Qact Qaw Qa7.
Import Qbv QZ QaV.
Import QLy QUu.
Import QbKc QduM QbX5 Q7p QahJ.
Import QhE Qel QDj.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem YihO input ctxt s0 k sys lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yl h=Yl s ->
evaluate(Qaxv.creation_cut early second,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yel ev rec watch ->Yen ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Yxz s ev msg bs ->Ydpq s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros D start main Sys Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target Fresh.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
refine(YfJ1 s bs pl rows n bo arr tx log buf address msg fence first lo start h pre early second r ev rec watch
(proj1 M0)Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Fresh _).
intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct Name as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YbBH s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(Yic7 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb watch
D Sys Handler U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).
exact(conj Lz W).
Qed.
End Loss.
End QduN.

Module QduO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa61 Qbub Qbrv QduN QLy Qbru Qaf6 QWp QSD QKJ QaAU QUK Qvg Qas QT Qah Qau Qb8 Qan QaK Qap QbQ Qaj QaD QawO QbY Qbr Qkl QQ Qa6 Qab Qai QJ Qac Qaa Qjr QN QG Qaw.
Import QhE Qel QDj.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem YfKz input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys Yz d ->
reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yl h=Yl s ->
evaluate(Qaxv.creation_cut early second,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yel ev rec watch ->Yen ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Yxz s ev msg bs ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
refine(YihO s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre early second r ev rec kb watch D Sys(Yn _ _ _ _ _ _ Dispatch Handler)
U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target _).
refine(YfxR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))
Fr Gap Floor Before After start kb Layout h early second Mh _).
refine(YbBV s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor Ybdd Ybdc).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(Yam _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yam _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold YbY;rewrite A,B;exact Scratch.
Qed.
End Loss.
End QduO.

Module QcHz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qa9G Qb9 QGm Qave QaIQ QaMZ Qcj QY Qf7 Qcc QaL QbS QbA Qvk.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



 
Section Push.
Context(bs tx msg fence first ev rec:word 64)(tail:list(word 64*word 64)).
Definition Ycaf(x:S):Prop:=
forall t child next,YaK t child next((ev,rec)::tail) ->
YzL x t ev rec ->Yb1 x t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj x msg i) ->
holds(suspended_output ev next)(memory t) ->Yok bs tx msg fence first t.

Lemma YkZ0(s x:S):
Ycaf s ->YzL s x ev rec ->
Yb1 s x bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj x msg i=Yj s msg i) ->
Ycaf x.
Proof.
intros Save Up Pres Msg t child next Ct Up' Pres' Msg' Out.
exact(Save t child next Ct(YbaM s x t ev rec Up Up')
(YeA s x t _ _ _ _ _ Pres Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I))Out).
Qed.

Lemma YkZ1 s root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YxP s tail ->Ybf s ev msg ->Ycp s ev rec ->
Yjs s bs tx msg fence first ev ->
YBf bs tx msg fence first s ->Ycaf s.
Proof.
intros C N Full Links Packet Log(Loc & _ & Saved & _)t child next Ct Up Pres Msg Out.
pose proof Up as(Hi & Keep & _ & Slots).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(YheX s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Up Pres Msg _ _ Saved).
- refine(conj _(conj Out(Yd0K s t ev rec bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybf,Y8 in Links |- *;unfold Yj in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm & addr & Ptr & Field & Key & Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj Key Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.
End Push.
End QcHz.

Module QciU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkh QaG0 Qbt8 Qa9G Quj Qug Q5W QbwM Qpx QcHy Qbrz Qaf6 QWp QarQ QciQ QSD QbpC QaIP Q8N Qvg Q8y QaMZ Quw QdA Qas Qxq QY QT Qb8 Qan QaK Qa1 Qap Qcc Qbu QaE Qgx Qaj QuH QaD Qpb Qbr Qkl QQ QbS Qab Qai QJ Qac Qaa QN QG Qaz Qad Qeu Qaw.
Import QdY QbKb QcaC QbGO QaMl BBCopy QaM QbQ.
Import QKJ QduO QLy QaeS QDj QhE Qel Qa7.
Import QZ QIQ Qb9.
Import QcHz QaIQ.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.


Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YdM6(s h pre:S)second:Prop:=
exists ev rec,YG ev /\w2n rec+104<=w2n ev /\
Yaw s ev rec /\Yaw pre ev rec /\
Yj pre ev 112=Yj s ev 112 /\YeG s pre bs tx msg fence first /\
YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo /\
YBf bs tx msg fence first pre /\
(Qbt8.current_key h pre ev bs /\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\Yn5 pre ev rec /\
(exists tail root stack,YaK pre ev rec tail /\nested_frames root stack((ev,rec)::tail) /\
(exists hp,Yo pre hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\w2n hp<=scratchStart /\YjB bs pl rows n bo arr tx log buf msg fence first pre /\
YzL s pre ev rec /\
(forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i) /\
Ycaf bs tx msg fence first ev rec tail s)) /\
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre /\
(forall prior,evaluate(Qaxv.creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) /\
(forall post,YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->
record_words pre post rec ->
(forall i,i=168 \/i=176 ->Yj post ev i=Yj pre ev i) ->
YBf bs tx msg fence first post) /\
(forall post z,YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->
record_words pre post rec ->
(forall i,i=168 \/i=176 ->Yj post ev i=Yj pre ev i) ->
Yaw z ev rec ->
(forall q,w2n rec<=w2n q ->memory z q=memory post q) ->
YmC post z bs tx msg fence first ->
YBf bs tx msg fence first z) /\
(forall t,YbRh pre t bs tx msg fence first ->YBf bs tx msg fence first t).

Definition creation_setup(s:S):Prop:=
forall d second h pre r,
reached YU s Yz d ->Yl d=Yl s ->
reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
Yl h=Yl s ->evaluate(creation_prefix second,h)=(r,pre) ->
YaU r ->
YdM6 s h pre second.

Lemma YgLs input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->YBf bs tx msg fence first(dec_clock x) ->
log_ready x bs tx msg fence first ->
creation_setup(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old Logs
d second h pre r LocalSite Frame LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qkl.Yjt(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):
YjB bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->Yel ev rec' watch ->
Yen ev rec' watch ->cellP(dec_clock x)ev rec' watch(memory(dec_clock x)watch) ->
YeQ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre /\
QKJ.record_words(dec_clock x)pre rec').
{ intros rec' watch Gap' Cls Hand Cell.
exact(YfKz(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(YjR(dec_clock x)ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre & Keep).
pose proof LivePre as(((Pres & Stack & _ & Slot) & (Data & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _).
assert(Ok:YBW(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Y6D(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YTN(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YcqU(dec_clock x)pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y0f _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws & item & L & _ & _ & _ & _ & _ & _ & Rows).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo L
(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables & Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exact(YcWI(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)). }
split;[exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
-
exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1 & _ & _ & _ & Hp1 & _ & Hi1 & _ & AA & BB & CC & DD & _).
change(w2n hp1<=scratchStart)in Hi1;exists hp1.
refine(conj Hp1(conj _(conj _(conj Hi1(conj(conj IxPre(conj OrderPre Marks)) (conj Up(conj Handles _)))))));[lia|lia|].
exact(YkZ1 bs tx msg fence first ev rec tail(dec_clock x)root stack
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysf x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))Old). }
split;[exact LivePre|].
split.
{ intros prior Run.
exact(proj1(YfKz(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h prior true second None ev rec kb(ev+n2w 112)%w D Sys Dispatch LocalHit U P Time Sponge Order H Run I
Before After Buf Arena Fr Gap(proj1 Xs)Cls Hand Cell LayoutTick Init Seed Target)). }
split.
{ intros post(((Reg & St & _ & Field) & (_ & ap & bp & Link) & (_ & _ & PostMarks) & MsgPost & HighPost) & _)RecPost Fields.
refine(YcqU(dec_clock x)post ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 St)_
(Y0f _ _ _ _ _ _ _ Reg)_ _ Field(fun _=>PostMarks)Old).
- intros q([(i & Small & ->)|Above] & Ne);[|exact(HighPost q Above)].
exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))).
- intros i J;destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YTN pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))). }
split.
{ intros post z(((Reg & St & _ & Field) & (_ & ap & bp & Link) & (_ & _ & PostMarks) & MsgPost & HighPost) & _)
RecPost Fields Sz HiZ(KeepZ & MsgZ & MarksZ).
refine(YcqU(dec_clock x)z ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Sz)_
(YeA _ _ _ _ _ _ _ _(Y0f _ _ _ _ _ _ _ Reg)KeepZ)
_ _ _(fun _=>MarksZ)Old).
- intros q([(i & Small & ->)|Above] & Ne).
+ refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+ exact(eq_trans(HiZ q ltac:(lia))(HighPost q Above)).
- intros i J;refine(eq_trans(MsgZ i J)_);destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YTN pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- refine(eq_trans(HiZ _ _)Field).
rewrite Yq by(pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;
change(dimword 64)with 18446744073709551616;lia);lia. }
intro t.
exact(Ye7c(dec_clock x)pre t ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked))
(proj1(proj1(proj2 Xs))) (Ysf x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))
(proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End QciU.

Module QbpD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDj QPW QaEf Qa4m Qci Qxq QjN QT QU QaK Qbu Qgx QLv QFp Qaof QQu QaM QQ Qbp QaH QJ Qac Qag QiU QN Qay QRJ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition Ydxj(f:decl 64) (h t:S)r(ev:word 64) (Fail:S->Prop):Prop:=
exists target pre u last,
prefix_target YbU[] (Yh f)=Some target /\
evaluate(before_mark YbU(Yh f),h)=(None,pre) /\
Yx pre=Yx u /\
caller_path YbU target u(Yh f)h /\ reached(Yh f)h target u /\evaluate(target,u)=(r,last) /\
Yl t=Yl last /\ (Fail pre \/ ~Yrj pre t ev).

Lemma Yard(h t:S)f r ev(Fail:S->Prop):
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
(exists v,r=Some(panSem.Return v)) \/ (exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
evaluate(Yh f,h)=(r,t) ->
(forall pre,Yrj pre t ev ->Fail pre) ->
(exists exn,evaluate(before_mark YbU(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/
Ydxj f h t r ev Fail.
Proof.
intros Kind Shape Run Lost.
assert(C:exists target,prefix_target YbU[] (Yh f)=Some target).
{ destruct Kind as[->| ->];[exists YQb;exact(proj1 call_cut)|exists YQc;exact(proj1 cc_cut)]. }
destruct C as(target & Cut).
enough((exists exn,evaluate(before_mark YbU(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t)) \/
exists u last,caller_path YbU target u(Yh f)h /\reached(Yh f)h target u /\evaluate(target,u)=(r,last))as[(ex & Early)|(u & last & Path & Site & Bind)].
- left;exists ex;exact(conj Early(Lost t(YWC t ev))).
- right;destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
exists target,pre,u,last;refine(conj Cut(conj Exec(conj Data(conj Path(conj Site(conj Bind(conj Exit _))))))).
destruct(classic(Yrj pre t ev));[left;now apply Lost|now right].
- destruct Shape as[(v & ->)|(ex & ->)].
+ destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
+ destruct(YCt _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.

Lemma YiUc(s u y:S)op j ev(Fail:S->Prop):
(op=241 \/op=242) ->mapped s ->
eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->
source_work YI Yz s=Some j ->Yl y=Yl u ->
(forall pre,Yrj pre y ev ->Fail pre) ->
(forall pre t z v exn,Yrj pre t ev ->mapped t ->Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(Yve,z)=(None,v) ->Yl y=Yl v ->Fail pre) ->
let f:=Yaz op in
exists h t r,reached Yz s(Yh f)h /\Yl h=Yl s /\
evaluate(Yh f,h)=(r,t) /\
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some exn /\evaluate(Yve,z)=(None,u))) /\
((exists exn,evaluate(before_mark YbU(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/
Ydxj f h t r ev Fail).
Proof.
intros Op M Fetch Call W End Loss Caught f.
assert(Kind:f=guestFn_op_call \/f=guestFn_op_callcode)by(unfold f;destruct Op as[->| ->];[now left|now right]).
assert(Four:op=241 \/op=242 \/op=244 \/op=250)by tauto.
pose proof(Yis _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgY s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- destruct(YaiW _ s _ z op rv Four Cen Hop DL Run)as(h & t & value & AtH & En & HRun & HEnd).
assert(F:Yl y=Yl t)by(rewrite End;exact HEnd).
exists h,t,(Some(panSem.Return value));refine(conj AtH(conj En(conj HRun(conj(or_introl(ex_intro _ value(conj eq_refl F)))_)))).
refine(Yard h t f _ ev Fail Kind(or_introl(ex_intro _ value eq_refl))HRun _).
intros pre Tail;apply Loss;intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
destruct(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as(C & Path).
exact(conj(watch_frame o t y _ _ _ _ _ _ _ _ F C)(refund_trans _ _ _ Path(YAR _ _ F))).
- destruct(YaiV _ s _ z op exn Four Cen Hop DL Run)as(h & t & AtH & En & HRun & HEnd).
exists h,t,(Some(Exception(strlit "EvmErr")exn));refine(conj AtH(conj En(conj HRun(conj _ _)))).
+ right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z));exact(conj eq_refl(conj HEnd(conj eq_refl Handler))).
+ refine(Yard h t f _ ev Fail Kind(or_intror(ex_intro _ exn eq_refl))HRun _).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
intros pre Rt;exact(Caught pre t(set_var(strlit "err")exn(set_locals(locals s)z))u exn Rt
(YP _ _ _ _ HRun Mh)HEnd eq_refl Handler End).
Qed.
End QbpD.

Module QciV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 Qaa3 QDj QPb QPW QaEf QeL QT Qn9 QU Qap Qbg QCD QWz QhE QBF QLv QFp Qbr QatO QQ Qer Qqk Qab QaC QaY QJ Qac Qag Qj6 QN Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Definition clear_empty:prog 64:=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Definition Yas5(p:prog 64):=Seq Yamw(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))(Seq clear_empty p)).
Example funds_reject_shape:
Yyd=Yas5(Seq cr_s1 cr_s2) /\YAF=Yas5(Seq cr_s1(Seq cr_s2 cr_if)).
Proof. split;reflexivity. Qed.


Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>Ykc h x bs tx msg fence first ev rec a /\refund_path initial x).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yel ev rec a)
(Away:forall i,List.In i Yjf ->a<>(ev+n2w i)%w).


Lemma Yh3H(x z:state 64 F):
mapped x ->W x ->evaluate(clear_empty,x)=(None,z) ->W z.
Proof.
intros Mx Q Run.
pose proof(proj1(proj2(proj1 Q)))as Sx.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qav.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbI _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
refine(Ybmx h initial bs tx msg fence first ev rec a Fr Gap Away x(set_locals(locals x)u)G D B _ Q).
intros addr Free;apply Keep;intros i In;apply Free;cbn[Yjf List.In]in *;tauto.
Qed.

Lemma YevV p(s t:state 64 F)r:
Yd9(effect_function YcE 1)p=true ->
mapped s ->W s ->evaluate(p,s)=(r,t) ->YaU r ->W t.
Proof.
intros C M(Q & Path)Run Flow.
split;[exact(watch_stack p h s t ev rec 1 r bs tx msg fence first a C M Fr Gap Clear Run Flow Q)|].
exact(refund_trans initial s t Path(refund_stack p s t ev rec 1 r C M Fr(proj1(proj1(proj2 Q)))Run Flow)).
Qed.

Lemma YiUp(s t:state 64 F)p:
(p=Yyd \/p=YAF) ->mapped s ->W s ->evaluate(p,s)=(None,t) ->W t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck & _ & W1 & W2).
destruct(proj2 cr_shape)as(S1 & S2).
assert(Parts:exists q,p=Yas5(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|
exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q & -> & End).
unfold Yas5 in Run.
destruct(Ya3 _ _ _ _ Run)as(m1 & Push & Rest).
pose proof(YevV Yamw s m1 None Ck M Q Push Logic.I)as Q1.
pose proof(YP _ _ _ _ Push M)as M1.
destruct(YdH _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(Ya3 _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(Yh3H d m2 M1(watch_move h initial bs tx msg fence first ev rec a m1 d eq_refl Q1)Rc)as Q2.
pose proof(YP _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3 & St1 & Rest2).
rewrite S1 in St1.
pose proof(YcdH h initial bs tx msg fence first ev rec a Fr Gap Away m2 m3 _ _ W1 Q2 St1)as Q3.
refine(watch_move h initial bs tx msg fence first ev rec a u(YcP m1 u(strlit "empty"))eq_refl _).
destruct End as[->| ->].
- rewrite S2 in Rest2;exact(YcdH h initial bs tx msg fence first ev rec a Fr Gap Away m3 u _ _ W2 Q3 Rest2).
- destruct(Ya3 _ _ _ _ Rest2)as(m4 & St2 & IfR).
rewrite S2 in St2.
pose proof(YcdH h initial bs tx msg fence first ev rec a Fr Gap Away m3 m4 _ _ W2 Q3 St2)as Q4.
exact(Yd4P h initial bs tx msg fence first ev rec a Fr Gap Away m4 u
(YP _ _ _ _ St2(YP _ _ _ _ St1 M2))Q4 IfR).
Qed.

Lemma YiUq(s t:state 64 F)p ex:
(p=Yyd \/p=YAF) ->mapped s ->W s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->W t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq Yamw q /\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];
unfold Yas5;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q & -> & Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso;exact(Yzt _(YmM 16)_ Safe m t ex(proj1(YP _ _ _ _ Push M))Rest).
- exact(YevV Yamw s t _(proj1 cr_checks)M Q Push eq_refl).
Qed.
End Rejection.

Lemma funds_entry {F} p q target(h pre u:state 64 F)ev:
mapped h ->evaluate(p,h)=(None,pre) ->Yx pre=Yx u ->
reached q h target u ->Yrj pre u ev.
Proof.
intros M Run Eq R o bs tx msg fence first rec a Fr Gap Cls Away(Regions & Cell).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Heap:Yk5 pre u).
2:{ exact(conj(conj(YTG o pre u _ _ _ _ _ Heap Regions)
(cellP_data pre u ev rec a _(eq_sym Eq)Cell))(refund_memory pre u Heap)). }
split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory u);reflexivity.
Qed.

Lemma YevQ {F} (pre m last t:state 64 F)ev r:
mapped m ->Yrj pre m ev ->Yl t=Yl last ->
(last=m \/evaluate(QCD.after_started,m)=(r,last)) ->YaU r ->
Yrj pre t ev.
Proof.
intros M Tail Exit End Fl o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
apply(watch_move o pre bs tx msg fence first ev rec a last t Exit).
destruct End as[->|Run];[exact W|].
exact(YevV o pre bs tx msg fence first ev rec a Fr Gap Cls _ m last r started_tail_checked M W Run Fl).
Qed.

Lemma Ygcy {F} (pre u m:state 64 F)ev p r:
mapped u ->Yrj pre u ev ->(p=Yyd \/p=YAF) ->
evaluate(p,u)=(r,m) ->(r=None \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
Yrj pre m ev.
Proof.
intros M Tail Kind Run Exit o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
destruct Exit as[->|(ex & ->)].
- exact(YiUp o pre bs tx msg fence first ev rec a Fr Gap Cls Away u m p Kind M W Run).
- exact(YiUq o pre bs tx msg fence first ev rec a Fr Gap Cls u m p ex Kind M W Run).
Qed.
End QciV.

Module QbwN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaM Q8v QbpD QciV QaEf Qbcd Qa4m Qxq QT Qkw QU QbF Qap Qbu QaE QCD QBF QLv QFp QQu Qbr QQ Qbp Qab QJ Qac Qag QN Qj3 Qaw QcE.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.
Section Funds.
Context(f:decl 64) (h pre u last t:S) (ev:word 64).
Local Abbreviation body:=(Yh f).
Hypotheses(M:mapped h) (Prefix:evaluate(before_mark YbU body,h)=(None,pre))
(Data:Yx pre=Yx u) (Exit:Yl t=Yl last)
(Bad:~Yrj pre t ev).

Lemma Yf2B en:
reached body h Ybm en ->Yx en=Yx u ->
YD en ev /\Ybd en.
Proof.
intros R En;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Prefix(eq_trans Data(eq_sym En))R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg & Sx & _) & _).
exfalso;apply N;pose proof(proj1 Sx)as(Ev & _ & Empty & _);exact(conj Ev Empty).
Qed.

Definition YcnN(r:option(result 64)):Prop:=
exists en mid value,r=Some(panSem.Return value) /\reached body h Ybm en /\
YD en ev /\Yx en=Yx u /\
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid /\YDt u en.

Lemma YiUj m r pay:
(pay=cc_pay \/pay=Yum) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(None,m) ->evaluate(QCD.after_started,m)=(r,last) ->
YaU r ->YcnN r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybm en /\Yx en=Yx u /\
evaluate(Ybm,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\YDt u en).
{ exact(YbLI _ _ _ _ _ Pay(proj1 Mu)Site Run). }
destruct C as(en & flag & mid & Reach & En & Gen & Frame & Started & Addresses).
destruct(Yf2B en Reach En)as(A & empty & Empty).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y0r _ _ _ Key Tail)as(value & ->).
pose proof(QCD.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj(eq_trans Exit Frame)Addresses)))))).
- exfalso;apply Bad.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(YaoH en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
refine(YevQ pre m last t ev r(YP _ _ _ _ Run Mu)_ Exit(or_intror Tail)Flow).
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
exact(watch_move o pre bs tx msg fence first ev rec a mid m Frame
(YgRC o pre bs tx msg fence first ev rec a Fr Gap Cls Away en mid flag Me
(funds_entry _ _ _ h pre en ev M Prefix(eq_trans Data(eq_sym En))Reach o bs tx msg fence first rec a Fr Gap Cls Away Q)Depth)).
Qed.

Lemma YiUk pay ex:
(pay=cc_pay \/pay=Yum) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
(forall en,reached body h Ybm en ->Y7 en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybm en /\Yx en=Yx u /\
evaluate(Ybm,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yl last=Yl mid).
{ destruct Pay as[->| ->];[exact(YbDP _ _ _ _ ex(proj1 Mu)Site Run)|exact(YboE _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en & mid & R & En & Gen & Frame).
destruct(Yf2B en R En)as(A & Empty).
apply Bad;exact(YhhI h pre en mid t f _ ev ex M Prefix(eq_trans Data(eq_sym En))R A Empty(Arena en R)Gen(eq_trans Exit Frame)).
Qed.

Lemma Yf2I reject pay r:
(reject=Yyd \/reject=YAF) ->(pay=cc_pay \/pay=Yum) ->
let test:=If YyF reject pay in
falls_through test=true ->reached body h(Seq test QCD.after_started)u ->
evaluate(Seq test QCD.after_started,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached body h Ybm en ->Y7 en) ->YcnN r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(funds_entry _ _ _ h pre u ev M Prefix Data Site)as Head.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaU r)by(destruct Flow as[(v & ->)|(ex & ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m & Test & Tail)|(_ & Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ exfalso;apply Bad;exact(YevQ pre m last t ev r(YP _ _ _ _ Test Mu)
(Ygcy pre u m ev reject None Mu Head Reject Test(or_introl eq_refl))Exit(or_intror Tail)Fl).
+ exact(YiUj m r pay Pay Mu Reach Test Tail Fl).
- pose proof(Yih test FT u last r Test)as Fall.
destruct Flow as[(v & ->)|(ex & ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ exfalso;apply Bad;exact(YevQ pre last last t ev _(YP _ _ _ _ Test Mu)
(Ygcy pre u last ev reject _ Mu Head Reject Test(or_intror(ex_intro _ ex eq_refl)))Exit(or_introl eq_refl)Fl).
+ exfalso;exact(YiUk pay ex Pay Mu Reach Test Arena).
Qed.
End Funds.


Lemma YiUe f(h pre u last t en:S)ev:
mapped h ->evaluate(before_mark YbU(Yh f),h)=(None,pre) ->
Yx pre=Yx u ->Yx en=Yx u ->
reached(Yh f)h Ybm en ->
Yl t=Yl last ->~Yrj pre t ev ->
exists rec,YG ev /\w2n rec+104<=w2n ev /\child_arena en rec.
Proof.
intros M Run Data En R _ Bad;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Run(eq_trans Data(eq_sym En))R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg & Sx & _) & _).
exfalso;apply N;exists rec;split;[exact Fr|split;[exact Gap|]].
destruct Sx as((_ & _ & _ & b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Low & Ord & _) &
(b1 & c1 & t1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto.
Qed.

Theorem YaVG(f:decl 64) (h t:S)r ev:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached(Yh f)h Ybm en ->Y7 en) ->
Ydxj f h t r ev(fun _=>False) ->
exists pre u,evaluate(before_mark YbU(Yh f),h)=(None,pre) /\
(exists target,caller_path YbU target u(Yh f)h) /\
Yx pre=Yx u /\YcnN f h u t ev r /\
(forall en,reached(Yh f)h Ybm en ->Yx en=Yx u ->
exists rec,YG ev /\w2n rec+104<=w2n ev /\child_arena en rec).
Proof.
intros Kind M Flow Ga(target & pre & u & last & Cut & Prefix & Data & Path & At & Run & Exit & [Bad|Bad]);[contradiction|].
exists pre,u;refine(conj Prefix(conj(ex_intro _ target Path)(conj Data(conj _ _)))).
2:{ intros en R E;exact(YiUe f h pre u last t en ev M Prefix Data E R Exit Bad). }
destruct Kind as[->| ->].
- destruct call_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,call_tail_shape in At,Run.
exact(Yf2I _ h pre u last t ev M Prefix Data Exit Bad YAF Yum r
(or_intror eq_refl)(or_intror eq_refl)Ft At Run Flow Ga).
- destruct cc_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,cc_tail_shape in At,Run.
exact(Yf2I _ h pre u last t ev M Prefix Data Exit Bad Yyd cc_pay r
(or_introl eq_refl)(or_introl eq_refl)Ft At Run Flow Ga).
Qed.
End QbwN.

Module QcaD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QciV QaXW QT Qn9 QU Qb8 Qap QWz QBF QLv QFp QatO QQ QaC QaY Qj6 QN Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context(ev rec:word 64).
Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev).

Lemma Yeh8(x z:S):
mapped x ->Yaw x ev rec ->evaluate(clear_empty,x)=(None,z) ->Yvh ev rec x z.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qav.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbI _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
refine(YaQW ev rec Fr Gap x(set_locals(locals x)u)G D B _ Sx).
intros addr Free;apply Keep;intros i In;apply Free;cbn[Yjf List.In]in *;tauto.
Qed.

Lemma YePE(s t:S)p:
(p=Yyd \/p=YAF) ->mapped s ->Yaw s ev rec ->
evaluate(p,s)=(None,t) ->Yvh ev rec s t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck & _ & W1 & W2).
destruct(proj2 cr_shape)as(S1 & S2).
assert(Parts:exists q,p=Yas5(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|
exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q & -> & End).
unfold Yas5 in Run.
destruct(Ya3 _ _ _ _ Run)as(m1 & Push & Rest).
pose proof(YaxV ev rec Fr Gap Yamw s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(YP _ _ _ _ Push M)as M1.
destruct(YdH _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(Ya3 _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(Yeh8 d m2 M1(proj1(proj1 Q1))Rc)as Q2.
pose proof(YP _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3 & St1 & Rest2).
rewrite S1 in St1.
pose proof(Ya76 ev rec Fr Gap m2 m3 _ _ W1(proj1(proj1 Q2))St1)as Q3.
assert(Final:Yvh ev rec m3 u).
{ destruct End as[->| ->].
- exact(Ya76 ev rec Fr Gap m3 u _ _ W2(proj1(proj1 Q3))Rest2).
- destruct(Ya3 _ _ _ _ Rest2)as(m4 & St2 & IfR).
rewrite S2 in St2.
pose proof(Ya76 ev rec Fr Gap m3 m4 _ _ W2(proj1(proj1 Q3))St2)as Q4.
exact(YvY ev rec m3 m4 u Q4(Ycyq ev rec Fr Gap m4 u
(YP _ _ _ _ St2(YP _ _ _ _ St1 M2))(proj1(proj1 Q4))IfR)). }
exact(YvY ev rec s m1(YcP m1 u(strlit "empty"))Q1(YvY ev rec m1 m2 u Q2(YvY ev rec m2 m3 u Q3 Final))).
Qed.

Lemma YePF(s t:S)p ex:
(p=Yyd \/p=YAF) ->mapped s ->Yaw s ev rec ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->Yvh ev rec s t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq Yamw q /\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];
unfold Yas5;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q & -> & Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso;exact(Yzt _(YmM 16)_ Safe m t ex(proj1(YP _ _ _ _ Push M))Rest).
- exact(YaxV ev rec Fr Gap Yamw s t 1 _(proj1 cr_checks)M Q Push eq_refl).
Qed.
End PaidReject.
End QcaD.

Module Qc0g.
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

Import QbzF Qa9G QaXW Qpx QcaD Qb8 QaK Qap QaE QCD QLv QFp QQ Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section PaidExit.
Context(start y:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Post:Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y.
Local Abbreviation L:=(YBf bs tx msg fence first).




Lemma YgAA(u last z v:S)ev rec ex:
mapped last ->Yaw u ev rec ->Yvh ev rec u last ->
Yl z=Yl last ->FLOOKUP(locals z)(strlit "err")=Some ex ->
evaluate(Yve,z)=(None,v) ->Yl y=Yl v ->L u ->L y.
Proof.
intros M Live A Z Err Catch End.
destruct(YaMQ start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo
M Z Err Catch End Post)as(e & r & E & R & B).
pose proof(proj1(proj1(proj1 A)))as(Ev & Cur & _).
unfold YD in E;rewrite Ev in E;injection E as <-.
rewrite Cur in R;injection R as <-.
exact(Yc4V start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo
Post(proj1(proj1 Live)) (proj1(proj2(proj1 Live))) (YvY ev rec u last y A B)).
Qed.



End PaidExit.
End Qc0g.

Module QcHA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaE QbGO QaYT QaXW QciN Q8v QcaD Qbcd Qxq QT QU Qb8 Qap Qbg QCD QBF QLv QFp QQu Qbr QQ Qbp Qab QJ Qac Qag QN Qj3 Qaw QcE.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.

Definition YbLF(f:decl 64) (h u t:S)ev(r:option(result 64)):Prop:=
exists en mid value,r=Some(panSem.Return value) /\reached(Yh f)h Ybm en /\
YD en ev /\Yx en=Yx u /\
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid /\
YDt u en /\(Ya67 u ev ->Y8o en ev).

Section Paid.
Context(f:decl 64) (h u last:S) (ev rec:word 64).
Local Abbreviation body:=(Yh f).
Hypotheses(M:mapped h) (Fr:YG ev) (Gap:w2n rec+104<=w2n ev)
(Live:Yaw u ev rec) (Bad:~Yvh ev rec u last).

Lemma paid_seed en:
reached body h Ybm en ->Yx en=Yx u ->
be en=be u ->memaddrs en=memaddrs u ->Yvh ev rec u en.
Proof.
intros R E B D.
refine(YaQW ev rec Fr Gap u en(f_equal snd E)D B _ Live).
intros a _;now rewrite(f_equal fst E:memory en=memory u).
Qed.

Lemma Yj3H m r pay:
(pay=cc_pay \/pay=Yum) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(None,m) ->evaluate(QCD.after_started,m)=(r,last) ->
YaU r ->YbLF f h u last ev r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybm en /\Yx en=Yx u /\
evaluate(Ybm,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\YDt u en /\(Ya67 u ev ->Y8o en ev)).
{ exact(YgAF _ _ _ _ _ ev Pay(proj1 Mu)Site Run). }
destruct C as(en & flag & mid & Reach & En & Gen & Frame & Started & Addresses).
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(paid_seed en Reach En
(eq_trans(reached_byte_order _ _ _ _ Reach)(eq_sym(reached_byte_order _ _ _ _ Site)))
(eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(proj1(proj1 Base))as Stack.
pose proof(proj1 Stack)as(A & _ & (empty & Empty) & _).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y0r _ _ _ Key Tail)as(value & ->).
pose proof(QCD.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj Frame Addresses)))))).
- exfalso;apply Bad.
pose proof(YaoH en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
pose proof(YeYo ev rec Fr Gap en mid flag Me Stack Depth)as W.
pose proof(YIL ev rec mid m Frame(proj1(proj1 W)))as Fm.
pose proof(YaxV ev rec Fr Gap _ m last 1 _ started_tail_checked
(YP _ _ _ _ Run Mu)(proj1(proj1 Fm))Tail Flow)as Ft.
exact(YvY ev rec u en last Base(YvY ev rec en mid last W(YvY ev rec mid m last Fm Ft))).
Qed.

Lemma Yj3I pay ex:
(pay=cc_pay \/pay=Yum) ->mapped u ->reached body h pay u ->
evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
(forall en,reached body h Ybm en ->Y7 en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybm en /\Yx en=Yx u /\
evaluate(Ybm,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yl last=Yl mid).
{ destruct Pay as[->| ->];[exact(YbDP _ _ _ _ ex(proj1 Mu)Site Run)|exact(YboE _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en & mid & R & En & Gen & Frame).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(paid_seed en R En
(eq_trans(reached_byte_order _ _ _ _ R)(eq_sym(reached_byte_order _ _ _ _ Site)))
(eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(Yc4Y ev rec Fr Gap en mid ex Me(Arena en R)(proj1(proj1 Base))Gen)as W.
apply Bad;exact(YvY ev rec u en last Base(YvY ev rec en mid last W
(YIL ev rec mid last Frame(proj1(proj1 W))))).
Qed.

Lemma Ycu8 reject pay r:
(reject=Yyd \/reject=YAF) ->(pay=cc_pay \/pay=Yum) ->
let test:=If YyF reject pay in
falls_through test=true ->reached body h(Seq test QCD.after_started)u ->
evaluate(Seq test QCD.after_started,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
(forall en,reached body h Ybm en ->Y7 en) ->YbLF f h u last ev r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaU r)by(destruct Flow as[(v & ->)|(ex & ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m & Test & Tail)|(_ & Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ exfalso;apply Bad.
pose proof(YePE ev rec Fr Gap u m reject Reject Mu Live Test)as W.
exact(YvY ev rec u m last W(YaxV ev rec Fr Gap _ m last 1 _ started_tail_checked
(YP _ _ _ _ Test Mu)(proj1(proj1 W))Tail Fl)).
+ exact(Yj3H m r pay Pay Mu Reach Test Tail Fl).
- pose proof(Yih test FT u last r Test)as Fall.
destruct Flow as[(v & ->)|(ex & ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+ exfalso;apply Bad;exact(YePF ev rec Fr Gap u last reject ex Reject Mu Live Test).
+ exfalso;exact(Yj3I pay ex Pay Mu Reach Test Arena).
Qed.
End Paid.
End QcHA.

Module Qc0h.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QcaB QbOI QaeS Qaf6 QWp QarQ QSD QaeR Qalb QaaU Qbgk QPW QaAU QUK QWK Qvg QauI Qas QY QT Qkb QXl QGP Qfq Qb8 Qan QZ Qap QbV QbQ Qaj QaD Qbr QpV QdN Qkl QyH QQ Qa6 QeV Qgf Qab QaMl Qai Qao QJ Qac Qag QkZ Qaa QN QbCZ QG Qy8 Qam QKi Qact Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Lemma length_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
YG ev ->w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->Yj z ev 32=Yj x ev 32.
Proof.
intros D start main Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN Yhe _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base & cap & top & _ & _ & Sp & Le & _).
pose proof(Ycz x ev rec St)as Low.
unfold Yj;destruct Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Bound:w2n rec<=w2n(ev+n2w 32)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(YaYD input ctxt s0 k sys sys en z target v(ev+n2w 32)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YghX start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
evaluate(Ydjn(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
YbiD bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,
Yaw x ev rec ->Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->Yj z ev 32=Yj x ev 32) ->
Tables s ->Live ev rec(ev+n2w 112)%w pre /\Yj pre ev 32=Yj s ev 32.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Alive)Init Safe Price Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
refine(length_step s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(I0 & Rx)Enter Body Good.
destruct(YgN Yqw _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)as(site0 & Site0 & Here0).
clear Visit Here site;rename site0 into site,Site0 into Visit,Here0 into Here.
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymf in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(YdN(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\Yj z' ev 32=Yj y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YbwK s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yi7 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(YaQ3 opcode h x site args Op Mh Visit Here _).
destruct(wmark(Ygx opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(YbkX opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
destruct Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
split;[|rewrite <-Rx;unfold Yj;apply High;destruct Fr as(Floor & Roof & _);change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(YdN(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(YZ4 en z val(fun y=>Live ev rec a y /\Yj y ev 32=Yj s ev 32)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E D B(Lu & Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact Ru.
* intros u y Fresh(Lu & Ru);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_ & _ & _ & _ & Hi).
rewrite <-Ru;unfold Yj;apply Hi;destruct Fr as(Floor & Roof & _);change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp).
exact(conj Ly(eq_trans Kp Rx)).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp).
exact(conj Lz(eq_trans Kp Rx)).
- split.
2:{ unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc0h.
