From Candidate Require Import ProofBatch0054 ProofBatch0006 ProofBatch0002 ProofBatch0055 ProofBatch0062 ProofBatch0073 ProofBatch0040 ProofBatch0047 ProofBatch0011 ProofBatch0003 ProofBatch0000 ProofBatch0077 ProofBatch0012 ProofBatch0024 ProofBatch0057 ProofBatch0007 ProofBatch0088 ProofBatch0058 ProofBatch0044 ProofBatch0028 ProofBatch0051 ProofBatch0076 ProofBatch0056 ProofBatch0074 ProofBatch0035 ProofBatch0021 ProofBatch0022 ProofBatch0018 ProofBatch0046 ProofBatch0039 ProofBatch0060 ProofBatch0023 ProofBatch0025 ProofBatch0045 ProofBatch0026 ProofBatch0036 ProofBatch0013 ProofBatch0009 ProofBatch0042 ProofBatch0080 ProofBatch0053 ProofBatch0034 ProofBatch0001 ProofBatch0065 ProofBatch0066 ProofBatch0005 ProofBatch0082 ProofBatch0014 ProofBatch0041 ProofBatch0084 ProofBatch0081 ProofBatch0064 ProofBatch0087 ProofBatch0069 ProofBatch0071 ProofBatch0086 ProofBatch0059 ProofBatch0038 ProofBatch0061 ProofBatch0010 ProofBatch0067 ProofBatch0020 ProofBatch0075 ProofBatch0049 ProofBatch0029 ProofBatch0032 ProofBatch0037 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0072 ProofBatch0004 ProofBatch0008 ProofBatch0063 ProofBatch0068 ProofBatch0030 ProofBatch0070 ProofBatch0031 ProofBatch0033 ProofBatch0019 ProofBatch0079 ProofBatch0078 ProofBatch0085 ProofBatch0083.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module Q0j.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qar QY QZ QaC QgO Qbs QeI QEE Qbj QaI Qaq Qas Qad Qae.

Open Scope N_scope.

Theorem Yfua {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YbW s bs tx ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp log ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\YbW t bs tx.
Proof.
intros Tables Read Ptr Stop Al Span Before After BG TG Domain Byte Write.
split.
- exact(YeXG s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After BG TG Domain Byte Write).
- pose proof Tables as(h&past&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
refine(Ydbo s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Read Ptr Stop(proj1 Span)Domain Byte _ _ _).
+unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(J:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(proj1 Ready)as(B&W&Wide&Contents).
destruct(YcA s hp _ _ _ _ Contents B Wide b len Seg)
as(_&_&Top).
specialize(Away log YJ b len J Seg).
unfold YB in Cell;unfold YU in Away;apply Write;lia.
Qed.
End Q0j.

Module QbLe.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QY QT QFr QU QZ QaC QgO QaH QQ QgD QQq Qab Qbs QeI Qgr Qac Qag Qb9 QJ QiX Q0j QaI QbLY QJI QTr QbLZ QbLc Qas QaQ QuD Qad Qa5 Qee QlF QaW Qcp Qae.

Import Qaq.

Open Scope N_scope.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Yfub {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybe z hp row ->
Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->
YMI z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec) /\
forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyE en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDf jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)
as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&
Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbW z bs tx).
{ apply(Yfua s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTo s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyS z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yau row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yx row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya7 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->
Yan z base off(Yx q) ->YaP z stop q ->
Yav(YS bs pl rows n bo arr tx log builder fence first)q ->
Yav(YZ q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YfuL z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(YfuJ z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast&ReadsLast).
destruct(YfuW z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_&CellsLast&LinkedLast&Message).
split;[exact(Ycl last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(YdM last t bs tx End ReadsLast)|split;[|split]].
- apply(YhD s t tx Floor);intros spec MemberSpec.
change(Yj(Yl t)tx(record_offset spec)=Yj s tx(record_offset spec)).
rewrite End;change(Yj last tx(record_offset spec)=Yj s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YA6 last t tx spec(f_equal(@Yy F)End)
(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros a Cell.
assert(OwnMsg:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Within:YB fence(w2n first-w2n fence)a)by(unfold YB in*;lia).
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold YB in Cell;apply Write;[left;lia|lia].
Qed.
End QbLe.

Module QbLf.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU QZ QaO QoX QQ QgD Qbb QeI Qb9 Qkk Qfi QlP QaI QbLZ Qaq Qas QaQ Qad Qa5 QaW Qcp.

Open Scope N_scope.

Theorem Yfuc {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first spec hp selected ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
let owns:=YS bs pl rows n bo arr tx log builder fence first in
R s ->YbW s bs tx ->List.In spec tx_rows ->record_offset spec<>8 ->
Yj s tx(record_offset spec)=Word(Yx selected) ->YaP s hp selected ->Yo s hp ->
mapped s ->Ya s(strlit "t")(Yx selected) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx.
Proof.
intros R owns Tables Reads Member Different Field Row Ptr Map Tab Run.
pose proof(proj1 Map)as Code.
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yo s frontier ->
YaR s tx spec row ->Ybe s frontier row ->
YYd t frontier(Yx row)(Yau row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct Bind as((_&Cell) &_&_).
assert(Eq:row=selected)
by(apply(Ya7 s hp hp row selected Ready(proj1 Row));congruence).
subst row;exact(proj1(Yd5u s t hp selected ret(proj1 Row)(proj2 Row)Code Tab Run)). }
destruct(Yd4x s t bs pl rows n bo arr tx log builder msg fence first transaction_fields
spec(Yx selected)ret Tables Member Field Map Tab Run Contents)as(TablesT&Keep&High).
split;[exact TablesT|].
pose proof Tables as(h&past&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(PtrT:Yo t hp)
by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
refine(Ydbo s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr PtrT(N.le_refl _)Domain Byte _ _ _).
- unfold Yj;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Live _ b len cell Seg Cell.
pose proof(YfuL s bs pl rows n bo arr tx log builder msg fence first
hp spec selected Tables Ptr Member Different Field(proj1 Row)base off q Which Slot Live)as ApartRows.
apply(YvG s t selected hp ret(proj1 Row)Code Tab Run).
intros(addr&size&Target&CellIn).
pose proof(ApartRows b len addr size Seg Target)as Disjoint.
unfold YU in Disjoint;unfold YB in*;lia.
Qed.
End QbLf.

Module QbLg.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU QZ QaH QoX QQ QgD Qbb Qb9 Qfi Qkk QlP QaI Qb32 QN Qaq Qas QaQ Qad QlF QaW QeP Qcp Qae.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Yfud {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->
mapped s ->Ya s(strlit "t")(Yx r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t/\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/YfW s tx peer) ->YfW t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Map T Run.
pose proof(proj1 Map)as Code.
destruct(Yd5u s t hp r ret(proj1 Linked)(proj2 Linked)Code T Run)as(Deleted&Links).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yo s frontier ->
YaR s tx spec row ->Ybe s frontier row ->
YYd t frontier(Yx row)(Yau row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct Bind as((_&Cell) &_&_).
assert(Eq:row=r)by(apply(Ya7 s hp hp row r Ready(proj1 Linked));congruence).
now subst row. }
destruct(Yd4x s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec(Yx r)ret Layout Member Slot Map T Run Contents)as(Tables&Keep&High).
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(Stop:Yo t hp)
by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists hp,r;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(proj1 Linked)as(Base&Width&Wide&_);exact(conj(conj Base(conj Width(conj Wide Deleted)))Links).
- destruct Own as[Impossible|(cap&other&Heap&Other&Row)];[contradiction|].
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists hp,other;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yep s t hp other Row Domain Byte).
assert(Apart:Yav(YZ other)r).
{ exact(YeoY s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell;apply(YvG s t r hp ret(proj1 Linked)Code T Run).
intros(addr&size&Target&CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold YU in Disjoint;unfold YB in*;lia.
Qed.
End QbLg.

Module QbLh.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QSg QU QaC QgO QQ QQq Qab Qbs QGU QeI Qac Qag Qb9 QJ QbLf Qazx Q0j QaI QbLg QTr Qas QaQ Qad Qee QlF QaW Qcp Qae.

Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Yfue {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
set(P:=fun st=>R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Reads&Ordered&Link);split.
- exact(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEj u v bs tx Reads(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Link spec Member)). }
destruct(YW7 en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yect clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&
hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t Early Domain Byte(conj Layout(conj Indexes(conj Floor Links)))).
- assert(Frame:Yxi s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
destruct(Yfua s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Indexes Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)as(_&ReadsZ).
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTo s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Ordered:YbY z tx).
{ apply(YhD s z tx Floor);intros spec Member;exact(Old _(transaction_field_fits spec Member)). }
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YyS z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaP z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h&current&H&Current&Linked).
change(Yj z tx 32=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya7 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
destruct(Yfuc z last bs pl rows n bo arr tx log builder msg fence first
storage_outer_row stop row value Tables ReadsZ Member ltac:(discriminate)Slot
Selected Stop M T Eval)as(TablesLast&ReadsLast).
destruct(Yfud z last bs pl rows n bo arr tx log builder msg fence first
stop storage_outer_row row value Tables Member Slot Selected Stop M T Eval)as(_&CellsLast&LinkedLast).
apply(Same last t(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
split;[exact TablesLast|split;[exact ReadsLast|split]].
+apply(YhD z last tx Ordered);intros spec MemberSpec;exact(CellsLast _(transaction_field_fits spec MemberSpec)).
+intros spec MemberSpec;exact(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec)))).
Qed.
End QbLh.

Module QbLi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbg QaB Qch QjP QT Qbr QaN Qac Qag Qaf QJ Qbo QN Qdb Qay.

Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Definition Y6f:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Definition YH5:=Call(Some(None,None))(strlit "jdel")Y6f.
Local Definition Yfuf:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition Yfug:=Seq YH5 Yfuf.
Local Definition after_lookup:=
match clear_storage with Dec _ _ _(DecCall _ _ _ _ body)=>body|_=>Skip end.
Local Definition Yfuh:=match after_lookup with Seq p _=>p|_=>Skip end.
Local Definition on_hit:=match after_lookup with Seq _ q=>q|_=>Skip end.
Local Definition lookup_mark(p:prog 64):=
match p with Seq(If _(panLang.Return _)Skip)(Dec _ _ _ _)=>true|_=>false end.
Local Definition Yfui(p:prog 64):=
match p with Seq(Call _ f _)(panLang.Return _) =>bool_decide(f=strlit "jdel")|_=>false end.

Local Example clear_prefix_checked:
prefix_target lookup_mark[]clear_storage=Some after_lookup/\
prefix_target Yfui[]on_hit=Some Yfug/\
arithmetic_read_only(arithmetic_reader 10)(before_mark lookup_mark clear_storage)=true/\
arithmetic_read_only(arithmetic_reader 10)Yfuh=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example after_lookup_shape:after_lookup=Seq Yfuh on_hit.
Proof. reflexivity. Qed.

Local Example journal_delete_decl:
FLOOKUP Yi(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem Yfuj {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
Yy t=Yy s \/
exists caller en last value,reached clear_storage s YH5 caller/\
reached clear_storage s journal_del en/\Yl en=Yl caller/\
evaluate(journal_del,en)=(Some(panSem.Return value),last) /\Yl t=Yl last.
Proof.
intros Code Run.
destruct clear_prefix_checked as(Lookup&Delete&Pure&Guard).
destruct(YgF _ _ _ _ Lookup _ _ _ _ _(reached_root _ _)Run)
as(u&result&Path&At&_&Suffix).
destruct(YjO _ _ _ _ _ Path _ _ Suffix)as(v&Full&Frame).
rewrite Run in Full;injection Full as<-.
rewrite after_lookup_shape in At,Suffix.
rewrite evaluate_eqn in Suffix;cbn[evaluate_body]in Suffix;rewrite fix_clock_evaluate in Suffix.
destruct(evaluate(Yfuh,u))as[[out|]z]eqn:Gate.
- left;assert(Out:out=panSem.Return ret)by(congruence);assert(EndState:z=result)by(congruence).
subst out z.
destruct(YfH _ _ _ _ _ Path)as(mid&Prefix&Entry).
pose proof(Ydk _(@YbQ F 10)
_ Pure s mid None Code Prefix)as Begin.
pose proof(Ydk _(@YbQ F 10)
_ Guard u result(Some(panSem.Return ret))
(YP _ _ Code _ _ At)Gate)as End.
change(Yy(Yl t)=Yy s).
rewrite Frame;change(Yy result=Yy s).
now rewrite End,<-Entry,Begin.
- pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Hit.
destruct(YgF _ _ _ _ Delete _ _ _ _ _ Hit Suffix)
as(caller&stop&Cut&Tail&_&Exec).
destruct(YjO _ _ _ _ _ Cut _ _ Exec)as(w&Whole&Same).
rewrite Suffix in Whole;injection Whole as<-.
destruct(YaD YH5 Yfuf caller stop ret eq_refl Exec)
as(after&Call&Return).
unfold Yfuf in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return.
injection Return as<- <-.
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Seen.
destruct(YbC _ _ _ _ _ Call Logic.I)
as(vs&body&ls&rt&value&last&Args&Look&Body&_& ->).
assert(Entered:entry_call caller(strlit "jdel")Y6f body ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply YkC;exact Call]]. }
pose proof(YP _ _ Code _ _ Seen)as C.
unfold lookup_code in Look;rewrite C,journal_delete_decl in Look.
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
right;exists caller,(set_locals ls(dec_clock caller)),last,value.
split;[exact Seen|split;[|split;[reflexivity|split;[exact Body|]]]].
+exact(reached_child _ _ _ _ _ _ Seen(called_run _ _ _ _ _ _ _ Entered)).
+now rewrite Frame,Same.
Qed.
End QbLi.

Module QbLj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QY QT QbLh QbLW QbLX QbLd QaC QQ Qa8 QGU QeI Qac Qag QaI QN Qaq Qaz QbLi Qby QaQ Qee QlF QaW QB9.

Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).

Theorem Y3O {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEj u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfuj en t ret(proj1 Map)Run)
as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live&Indexes&Ordered&Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked
(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
- destruct(YS9 en caller(YH5)(strlit "jdel")Y6f
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym3 en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Same last t(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(Yfue en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))
as(Live&IndexesLast&OrderedLast&LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+intros a High;change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(YfuF en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(Yl z)a=memory en a);rewrite Entry;exact(Scratch a High).
+intros a Cell;change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(YfuI en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(Yl z)a=memory en a);rewrite Entry;exact(Message a Cell).
Qed.

Theorem Yfuk {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
destruct(Y3O en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Run)
as(Tables&Indexes&Ordered&Linked&Scratch&Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End QbLj.

Module QbLk.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbg QY QT QbKq QbLe QU QaC QQ Qa8 Qab QGU QeI Qac Qag Qaf QJ Qeu QbLj QaI QJI QN Qas Qaz Qby QaQ QuD Qad Qa5 Qee QlF QaW QB9.

Open Scope N_scope.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=
commit_writer f||arithmetic_reader 10 f||
match fuel with
|O=>false
|S k=>match FLOOKUP Yi f with
|Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p
|None=>false
end
end.

Local Example commit_control:
checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.

Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.

Import Qaq.

Theorem YZV {F}(en t:state 64 F)ret(P:state 64 F->Prop):
code en=Yi ->
(forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v) ->
Yxc commit en P commit_writer ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->P en ->P t.
Proof.
intros Code Same Writers Run Seed.
assert(Callees:forall fuel,Yxc commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;
cbn[indexed_commit_callee]in Check;
repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[
pose proof(YP _ _ Code _ _ Visit)as C;
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);
exact(Same(Yl u)(Yl v)
(@YbQ F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B Inv)].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as<- _ _|discriminate Lookup].
exact(YLm commit en P Code(fun _=>false)(indexed_commit_callee fuel)
IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Same(Yl t)t eq_refl eq_refl eq_refl).
exact(YLm commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _
(reached_root _ _)Run Logic.I(Same en(Yl en)eq_refl eq_refl eq_refl Seed)).
Qed.

Theorem Yful {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->
reached jset before(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybe z hp row ->
Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YMI z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec) /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,YB msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Scratch&Message);split.
- exact(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEj u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:Yxc commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Scratch&Message).
pose proof(Ym3 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Yfub en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High.
rewrite(YfsG en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y3O u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(YZV en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))).
Qed.

Theorem Yfum {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->
reached jset before(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybe z hp row ->
Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YMI z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
destruct(Yful en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run)
as(Tables&Indexes&Ordered&Linked&Scratch&Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End QbLk.

Module QCB.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QY QT QEP QU QaC QQ Qa8 QeI QbLk QaI QN Qas Qaz Qby QuD Qee QlF QaW Qae.

Open Scope N_scope.

Definition Yow tx(key:word 64):=
w2n key+27<=w2n(tx:word 64)+72 \/(w2n Yz<=w2n key/\w2n key+20<=dimword 64).

Theorem Yfun {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya en(strlit "addr")address ->Yow tx address ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(Yfum en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx1 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End QCB.

Module QbLl.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QPJ QagM QT Qu4 QQ QeI QaI QN Qad Qbp Qee QlF QaW Qae.

Open Scope N_scope.

Local Abbreviation copy_body:= (Yh guestFn_acct_copy).

Theorem Yfuo {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
table_heap_frame s t hp(Yab hp(n2w 56)).
Proof.
intros Map Ptr Al Hi Run.
destruct(YdVm s t hp ret Map Ptr Hi Run)as(_&Span&G&Keep).
set(next:=Yab hp(n2w 56))in*.
assert(Aligned:aligned 3 next).
{ apply aligned_iff in Al;apply aligned_iff.
change(w2n hp mod 8=0)in Al.
unfold next;change 56 with(8*7);rewrite YcPh by
(try exact Al;change(w2n Yz)with 2952790016 in Hi;
change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
constructor.
- exact Ptr.
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Aligned.
- lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Domain.
- exact Byte.
- exact Keep.
Qed.

Theorem Yfup {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Run.
pose proof Layout as(hp&old&fresh&warm&Ptr&Align&Hi&_).
exact(Yr0 s t bs pl rows n bo arr tx log builder msg fence first
hp(Yab hp(n2w 56))Layout Indexes Floor Links(Yfuo s t hp ret Map Ptr Align Hi Run)).
Qed.
End QbLl.

Module QbLm.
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
Import QT QU QHd Qax Qck Qdv Qaf Qao QJ QcP QN QaAA.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation Yfuq:= (strlit "modify_state_commit").

Local Definition Yfur(p:prog 64):bool:=
match p with Seq a(DecCall _ _ f _(Seq(If _ _ _) (panLang.Return _))) =>
invokes_name(strlit "set_account")a&&bool_decide(f=strlit "acct_is_empty")
|_=>false end.

Local Definition Yfus key account(p:prog 64):bool:=
match p with panLang.Call(Some(None,None))f[Var Local k;Var Local v] =>
bool_decide(f=Yfuq) &&bool_decide(k=key) &&bool_decide(v=account)
|_=>false end.

Local Definition Yfut:=Yfus(strlit "sender")(strlit "s").
Local Definition Yfuu:=Yfus(strlit "recipient")(strlit "r").
Local Definition transfer_names:=Eval vm_compute in call_closure 5000[](Qdv.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition other_commit p:=invokes_name Yfuq p&&negb(Yfut p||Yfuu p).
Local Definition Yfuv mark(p:prog 64):bool:=
match p with Seq a b=>mark a&&negb(mark b)|_=>false end.

Local Example commit_origins_checked:
YBf Yfur Ymj(fun f=>bool_decide(f=Yfuq)) /\
excludes_site(YhU Yfur Ymj)(fun _=>true)move=true/\
forallb(YaG other_commit transfer_callee)(functions guestAst)=true/\
excludes_site other_commit transfer_callee move=true/\
YBf Yfut(Yfuv Yfut)Ymj/\
excludes_site(YhU Yfut(Yfuv Yfut))(fun _=>true)move=true/\
forallb(YaG(Yfuv Yfut)transfer_callee)(functions guestAst)=true/\
scoped_slot(strlit "sender")(Yfuv Yfut)transfer_callee move=true/\
YBf Yfuu(Yfuv Yfuu)Ymj/\
excludes_site(YhU Yfuu(Yfuv Yfuu))(fun _=>true)move=true/\
forallb(YaG(Yfuv Yfuu)transfer_callee)(functions guestAst)=true/\
scoped_slot(strlit "recipient")(Yfuv Yfuu)transfer_callee move=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example commit_decl:
FLOOKUP Yi Yfuq=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[transfer_callee].

Local Lemma Yfuw key account site args:Yfus key account site=true ->
YN site Yfuq args ->args=[Var Local key;Var Local account].
Proof.
intros Mark Call;unfold Yfus in Mark.
repeat match type of Mark with
|context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
cbn[YN]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix V];apply andb_true_iff in Prefix as[_ K].
apply bool_decide_spec in K,V;subst;reflexivity.
Qed.

Local Lemma Yfux {F}(s:state 64 F)operand account key ls rt:
code s=Yi ->Ya s operand key ->
QJ.entry_call s Yfuq[Var Local operand;Var Local account]commit ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Key(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(FLOOKUP(locals s)account)as[v|]in Args;[injection Args as<-|discriminate].
unfold lookup_code in Lookup;rewrite Code,commit_decl in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Local Lemma Yfuy {F}(en caller:state 64 F)mark site:
YBf mark(Yfuv mark)Ymj ->
excludes_site(YhU mark(Yfuv mark))(fun _=>true)move=true ->mark move=false ->
code en=Yi ->reached move en site caller ->mark site=true ->
exists p,reached move en p caller/\Yfuv mark p=true.
Proof.
intros(Decl&Parents)Root Off Code At Mark.
destruct(Yf8 mark(Yfuv mark)Ymj Decl Parents move en caller site
Code Root Off At Mark)as(p&s&Visit&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[Yfuv]in Good;apply andb_true_iff in Good as[Left Right].
inversion Edge;subst.
- exists(Seq site p2);split;[exact Visit|unfold Yfuv;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Theorem YMQ {F}(en seen:state 64 F)sender recipient:
code en=Yi ->Ya en(strlit "sender")sender ->
Ya en(strlit "recipient")recipient ->reached move en commit seen ->
Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Sender Recipient Visit.
destruct commit_origins_checked as((Decl&Parents) &Root&Only&InRoot&
SenderOrigin&SenderRoot&StableSender&ScopedSender&
RecipientOrigin&RecipientRoot&StableRecipient&ScopedRecipient).
destruct(Yf8 Yfur Ymj(fun f=>bool_decide(f=Yfuq))
Decl Parents move en seen commit Code Root eq_refl Visit eq_refl)
as(site&caller&At&_& [Off|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Invoke:invokes_name Yfuq site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(YaT _ _ Only _ _ _ _ Code InRoot At)as Safe.
unfold other_commit in Safe;rewrite Invoke in Safe.
assert(C:code caller=Yi)by exact(YP _ _ Code _ _ At).
destruct(Yfut site)eqn:From.
- rewrite(Yfuw _ _ _ _ From Call)in Entry.
left;refine(Yfux caller(strlit "sender")(strlit "s")sender ls rt C _ Entry).
destruct(Yfuy en caller Yfut site SenderOrigin SenderRoot eq_refl Code At From)
as(p&P&Mark).
unfold Ya;rewrite(YbQg(strlit "sender")(Yfuv Yfut)transfer_callee
StableSender move ScopedSender en caller p Code P Mark);exact Sender.
- assert(To:Yfuu site=true)by(destruct(Yfuu site);[reflexivity|discriminate Safe]).
rewrite(Yfuw _ _ _ _ To Call)in Entry.
right;refine(Yfux caller(strlit "recipient")(strlit "r")recipient ls rt C _ Entry).
destruct(Yfuy en caller Yfuu site RecipientOrigin RecipientRoot eq_refl Code At To)
as(p&P&Mark).
unfold Ya;rewrite(YbQg(strlit "recipient")(Yfuv Yfuu)transfer_callee
StableRecipient move ScopedRecipient en caller p Code P Mark);exact Recipient.
Qed.
End QbLm.

Module Q7e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QCB QU QbLl QaC QQ Qa8 Qe8 Qab QdW Q45 Qaf Qao QJ Qbw QN QdF Qaz Qby Qam QB9 QbLm.

Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).

Local Example transfer_writers_checked:
FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
YeH(strlit "acct_copy")=true/\YeH(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem Yfuz {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Yow tx sender ->Yow tx recipient ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\ forall a,Parameters.scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym3 en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,Ya z(strlit "addr")address/\Yow tx address).
{ destruct(YMQ en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address&Addr&Range).
destruct(Yfun z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New&NewIndexes&NewFloor&NewLinks&High).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))High).
Qed.

Theorem Yfv0 {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Yow tx sender ->Yow tx recipient ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run.
exact(proj1(Yfuz en z t bs pl rows n bo arr tx log builder msg fence first sender recipient ret
M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run)).
Qed.

Theorem Yfv1 {F}(en caller:state 64 F)site bs pl rows n bo arr tx log builder msg fence first sender recipient:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Yow tx sender ->Yow tx recipient ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
(forall p args,YN p(strlit "get_account")args ->
YcE move_body en R p(strlit "get_account")args) ->
reached move_body en site caller ->Ydcf site=true ->R caller.
Proof.
intros R Map Ready Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Read At Mark.
refine(Ydcm en caller site R Map Ready _
(fun p Good=>YddJ en p bs pl rows n bo arr tx log builder msg fence first Map Ready Read Good)
_ At Mark).
- intros s t;exact(Yel s t bs pl rows n bo arr tx log builder msg fence first).
- intros p f args Allowed Here.
unfold transfer_writer in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[ReadName|CopyName]|WriteName].
+apply bool_decide_spec in ReadName;subst f;exact(Read p args Here).
+apply bool_decide_spec in CopyName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YcF s t(strlit "acct_copy")args body ls rt r(proj1 Ms)
(proj1(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)(proj1 transfer_writers_checked)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
destruct(Yel s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)as(Layout&Indexes&Floor&Links).
exact(Yfup z t bs pl rows n bo arr tx log builder msg fence first
ret Ms Layout Indexes Floor Links Run).
+apply bool_decide_spec in WriteName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YcF s t(strlit "modify_state_commit")args body ls rt r(proj1 Ms)
(proj2(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)(proj1(proj2 transfer_writers_checked))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached move_body en commit z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
exact(Yfv0 en z t bs pl rows n bo arr tx log builder msg fence first
sender recipient ret Map
(Yel s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run).
Qed.
End Q7e.

Module QbLn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaio QfI Qbg QaB QY QT QU Qu4 QQ QaWQ Qab Qac Qag Qaf QJ Qbo QN QdF Qa2b Qad Qbp Qam Qaip Qay Qae.

Open Scope N_scope.

Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y89(strlit "r"))
(Seq add_amount(Seq(Ydct(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yh guestFn_u256_add,fields)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem Yfv2 {F}(s t:state 64 F)(R:state 64 F->Prop)ret:
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YQ1 _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)
as(vs&body&ls&shape&value&loaded&finish&Args&Lookup&_&ReadRun&AtCopy&Tail& ->).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(YaD(Y89(strlit "r"))_ before finish ret eq_refl Tail)
as(copied&Copy&Suffix).
destruct(Ydcw before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaD add_amount _ copied finish ret eq_refl Suffix)as(sum&Add&Rest).
destruct(Yc1 copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YP _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@Yta F 8(strlit "u256_add")eq_refl vals fn ls' sh
L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yy sum=Yy copied).
{ change(Yy(Yl sum)=Yy copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YDN];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUM copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(YaD(Ydct(strlit "r"))_ sum finish ret eq_refl Rest)
as(updated&Write&CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yz)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(Ydcy sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals&Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1&_&E1&_).
destruct(evaluate_invariants _ _ _ _ Write)as(D2&_&E2&_).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yo;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(Ydcu sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yz);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YQ _ _ _ _ Write(YQ _ _ _ _ Add(YQ _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaD commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved&Committed&Return).
apply Ypb in Return;subst finish.
destruct(Yc1 updated saved None(strlit "modify_state_commit")_ Committed)
as(proc&locals' &result_shape&res&final&Entry&Call&Exit&_).
pose proof Entry as(argv&_&Look&_).
pose proof(Yai updated _ _ _ _ _ _ _ _(YP _ _(proj1 Map)_ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End QbLn.

Module Q9T.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QCB QU QbLn Q7e QaC QQb QaN QQ Qa8 Qab Qe6 QdW Qag Q45 Qaf Qao QJ Qbw Qaa QN QdF Qaz Qby Qam.

Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target Ydcd[]move=Some receiver_balance_suffix/\
Ydcd receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.
End Q9T.

Module QbLo.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qeb QaA QY QT QCB QU Qail QM8 QaH QQ QeI Qgr Qac Qag Qb9 QaI QJI QTr QbLc QN QdF Qaq Qas QaQ QuD Qad Qa5 Qee QlF QWF QaW Qcp.

Open Scope N_scope.

Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma Yfv3 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YfW s tx account_reads ->YZo s tx.
Proof.
intros Tables(hp&row&Ptr&Field&Linked).
destruct(YyS s bs pl rows n bo arr tx log builder msg fence first
account_reads(Yx row)Tables read_row Field)
as(h&actual&Heap&_&Address& (Slot&Width&_) &Ready&_).
assert(Eq:actual=row)by(exact(Ya7 s h hp actual row Ready(proj1 Linked)Address)).
subst actual;exists hp,row;exact(conj Ptr(conj Slot(conj Linked Width))).
Qed.

Theorem Yfv4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yan s tx 8(Yx row) ->YaP s hp row ->
Yau row=20 ->YMI s hp row addr) ->
evaluate(YdX 8 "addr",s)=(None,t) ->R t/\
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables& (Read&Block) &Floor&Links).
destruct Read as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&_&_&_&_&_&_&Ts&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(Yk9 s t 8 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Run)
as(en&fin&ret&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yel s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)
as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yj en tx(record_offset account_reads)=Word(Yx row)).
{ change(Yj(Yl en)tx 8=Word(Yx row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Safe:YMI en hp row addr).
{ destruct(KeyRange hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(YdcN s en hp row addr Entry Resident). }
destruct(YfuW en fin bs pl rows n bo arr tx log builder msg fence first
hp account_reads row addr(n2w 1)ret TablesE read_row Field(Yh3 s en hp row Entry Linked)
PtrE Align Hi Safe Me T K V Body)as(New&Cells&Kept&Regions).
assert(Layout:Yam t bs pl rows n bo arr tx log builder msg fence first)
by(exact(Ycl fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->YfW t tx spec).
{ intros spec Member;exact(YA6 fin t tx spec(f_equal(@Yy F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+exact(Yfv3 t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+exact(Y6q s t bs pl rows n bo arr tx log builder msg fence first
account_reads "addr" addr Tables Block read_row Map Addr Run).
+apply(YhD en t tx OrderE);intros spec Member.
change(Yj(Yl t)tx(record_offset spec)=Yj en tx(record_offset spec)).
rewrite Exit;exact(Cells _(field_fit spec Member)).
+exact LinksT.
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
End QbLo.

Module QbLp.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import QaA Qbd QY QjI QT QU Qno QZ Qail Qg6 QbLo QaH QQ QgD Qbb Qac Qag Qb9 Qoh Qbj QaI QJI QN Qaq QdF Qas QaQ QuD Qad Qa5 Qee Qbt QlF QaW QeP Qcp.

Open Scope N_scope.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp item spec peer:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yj s bs 72=Word(Yx item) ->Ybe s hp item ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx peer) ->
Ybe s hp peer ->Yav(YZ peer)item.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&Tx&_&Group&Unique&_)
Hp Fld BlockItem Member Slot TxItem.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(MemberBlock:List.In YaF(block_rows++[YaF]))
by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block MemberBlock)
as(pre&selected&post&Old& ((_&Cell) &_)).
destruct(Ybl s tx _ fresh spec Tx Member)
as(earlier&kept&later&Fresh& ((_&Other) &_)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(Yj s bs 72=Word(Yx selected))in Cell.
assert(First:selected=item).
{ apply(Ya7 s hp hp selected item(proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(Ya7 s hp hp kept peer(proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj(map Yx old)(map Yx fresh)Unique(Yx item)
(in_map Yx old item Selected)ltac:(rewrite Equal;exact(in_map Yx fresh peer Kept))).
Qed.

Theorem Yfv5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->
Yau row=20 ->YMI s hp row addr) ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables& (_&Block) &Floor&Links).
destruct Block as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(YoQ s t bs(Yx row)ret(proj1 Map)Bs Slot Run)
as(en&fin&value&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yel s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)
as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yj en bs 72=Word(Yx row)).
{ change(Yj(Yl en)bs 72=Word(Yx row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(RowE:YaP en hp row)by(exact(Yh3 s en hp row Entry Linked)).
assert(MemberBlock:List.In YaF(block_rows++[YaF]))
by(apply in_or_app;right;left;reflexivity).
assert(Safe:YMI en hp row addr).
{ destruct(Supported hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(YdcN s en hp row addr Entry Resident). }
destruct(YeYX en fin bs pl rows n bo arr tx log builder msg fence first
block_fields YaF row hp addr(n2w 1)value TablesE MemberBlock Field RowE
PtrE Align Hi Safe Me T K V Body)
as(stop&target&Next&Span&Address&Size&New&TablesF&Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain&_&Byte&_).
assert(Cells:forall off,off+8<=72 ->Yj fin tx off=Yj en tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->YfW fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h&peer&H&Peer&Row).
unfold Yo in PtrE,H;rewrite PtrE in H;injection H as<-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(Yqr fin hp stop peer(proj1 Span)).
apply(Yep en fin hp peer Row Domain Byte).
assert(Apart:Yav(YZ peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first
hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base&W&Wide&Contents).
destruct(YcA en hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ykj en fin hp row addr(n2w 1)value(proj1 RowE)PtrE Hi Me T K V Body
b len a Low Len Top((proj1(Yfg _ _))Apart b len Seg)Cell). }
assert(BlockF:YcG fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold Yj;rewrite(Keep bs 80).
+exact Field.
+left;left;left;split;reflexivity.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(Yel fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(conj TablesF(conj(conj(Yfv3 fin bs pl rows n bo arr tx log builder msg fence first
TablesF(LinksF(Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF)
(conj(YhD en fin tx OrderE(fun spec Member=>Cells _(field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End QbLp.

Module QbLq.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qeb QaA QaB Qcw Qar QT QCB QU QbLp QbLo QaH QQ QnT QMe Qab Qac Qag QiL QJ QJI QN Qaq QdF Qas QuD Qad Qa5 Qcp.

Open Scope N_scope.

Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Local Abbreviation block_mark:= (Yh guestFn_record_pre_state_read).

Section OptionalAccountFrame.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64)(tracked:word 64->Prop).
Local Abbreviation R:= (fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.

Local Lemma Yfv6(s t:state 64 F):
Yl t=Yl s ->R s ->R t.
Proof.
intro Frame;exact(Yel s t bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
Qed.

Hypothesis TxKey:forall(s:state 64 F)hp row,R s ->Yo s hp ->Yan s tx 8(Yx row) ->
YaP s hp row ->Yau row=20 ->YMI s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->Yau row=20 ->
YMI s hp row addr.
Hypothesis Owned:forall(s:state 64 F),R s ->forall a,tracked a ->
exists b len,YS bs pl rows n bo arr tx log builder fence first b len/\YB b len a.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
R t/\forall a,tracked a ->memory t a=memory s a.

Local Lemma Yfv7(s t:state 64 F):
R s ->(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->memory t a=memory s a) ->
forall a,tracked a ->memory t a=memory s a.
Proof.
intros Ready Frame a Track;destruct(Owned s Ready a Track)as(b&len&Region&Cell).
exact(Frame b len a Region Cell).
Qed.

Local Lemma Yfv8(s t:state 64 F):
Yl t=Yl s ->forall a,tracked a ->memory t a=memory s a.
Proof. intros Frame a _;exact(f_equal(fun st=>memory st a)Frame). Qed.

Local Lemma Yfv9 s t ret:
reached root start block_lookup_tail s ->R s ->Ya s(strlit "addr")addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t/\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
destruct(Yph root start s t addr ret At
(proj1(path_mapped _ _ _ _ Map At))Ptr Run)as[Same|(mark&marked&before&last&value&
AtMark&Entry&Key&Write&ReadEntry&_&AtRead&Read&Exit)].
- exact(conj(Yfv6 s t Same Live)(Yfv8 s t Same)).
- pose proof(Yfv6 s mark Entry Live)as Rm.
destruct(Yfv5 mark marked bs pl rows n bo arr tx log builder msg fence first
addr value(path_mapped _ _ _ _ Map AtMark)Rm Key(fun hp row=>BlockKey mark hp row AtMark Rm)Write)
as(Updated&KeepMark).
destruct(Witness before last ret AtRead(Yfv6 marked before ReadEntry Updated)Read)as(Rlast&KeepRead).
split;[exact(Yfv6 last t Exit Rlast)|].
intros a Track.
rewrite(Yfv8 last t Exit a Track), (KeepRead a Track),
(Yfv8 marked before ReadEntry a Track), (Yfv7 mark marked Rm KeepMark a Track).
exact(Yfv8 s mark Entry a Track).
Qed.

Theorem YfvA s t ret:
reached root start optional s ->R s ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t/\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
pose proof(path_mapped _ _ _ _ Map At)as Ms.
rewrite(proj1 installed_account_marks)in At,Run.
destruct(YaD(YdX 8 "addr") (YmO optional)s t ret eq_refl Run)
as(u&Mark&Tail).
destruct(Yfv4 s u bs pl rows n bo arr tx log builder msg fence first addr
Ms Live Ptr(fun hp row=>TxKey s hp row Live)Mark)as(Ru&KeepFirst).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Mark))as AtTail.
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u addr Ptr Mark)as Au.
destruct(Yx3 _ _ u t addr ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- split;[exact(Yfv6 u t Same Ru)|].
intros a Track;rewrite(Yfv8 u t Same a Track).
exact(Yfv7 s u Live KeepFirst a Track).
- pose proof(Yfv6 u mark Entry Ru)as Rm.
assert(Mm:mapped mark).
{ change(mapped(Yl mark));rewrite Entry;exact Mu. }
destruct(Yfv4 mark marked bs pl rows n bo arr tx log builder msg fence first
addr Mm Rm AddrM(fun hp row=>TxKey mark hp row Rm)MarkM)as(Rmarked&KeepSecond).
destruct(Yfv9 marked last value
AtBlock Rmarked(YDr mark marked addr AddrM MarkM)Read)as(Rlast&KeepRead).
split;[exact(Yfv6 last t Exit Rlast)|].
intros a Track;rewrite(Yfv8 last t Exit a Track), (KeepRead a Track),
(Yfv7 mark marked Rm KeepSecond a Track), (Yfv8 u mark Entry a Track).
exact(Yfv7 s u Live KeepFirst a Track).
Qed.
End OptionalAccountFrame.

Section OptionalAccount.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64).
Local Abbreviation R:= (fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Hypothesis TxKey:forall(s:state 64 F)hp row,R s ->Yo s hp ->Yan s tx 8(Yx row) ->
YaP s hp row ->Yau row=20 ->YMI s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->Yau row=20 ->
YMI s hp row addr.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t.

Theorem YfvB s t ret:
reached root start optional s ->R s ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros At Live Ptr Run.
refine(proj1(YfvA root start bs pl rows n bo arr tx log builder msg fence first addr
(fun _:word 64=>False)Map TxKey BlockKey _ _ s t ret At Live Ptr Run)).
- intros u Ready a[].
- intros st fin value Visit Ready Read;split;[exact(Witness st fin value Visit Ready Read)|intros a[]].
Qed.
End OptionalAccount.
End QbLq.

Module Qm5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qcw Qbd QY QT QCB QU Qan Qaj QbLq QOd QaH QQ QbT QcB Qab Qai Qbs Qb9 QJ Qaa QaI QJI QMy QN Qaq QdF Qas QG QaQ QuD Qad Qa5 Qbt Qcp Qae.

Open Scope N_scope.

Local Abbreviation optional:= (Yh guestFn_get_account_optional).

Definition YcL(bs addr:word 64):=
w2n addr+27<=w2n bs+80 \/(w2n Yz<=w2n addr/\w2n addr+20<=dimword 64).

Local Lemma block_read_table_after_record {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp row:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->
w2n bs+80<=w2n(Yx row).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&_&_&Group&_&Bounds)
Heap Slot Linked.
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Member:List.In YaF(block_rows++[YaF]))
by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block Member)
as(pre&chosen&post&Old& ((_&Cell) &_)).
assert(InRow:List.In chosen((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready&Apart).
assert(Same:chosen=row).
{ apply(Ya7 s hp hp chosen row Ready(proj1 Linked));change(Yj s bs 72=Word(Yx chosen))in Cell;
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(Head:YZ row(Yx row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold YU in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.

Theorem YfvC input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start optional s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock t ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->YcL bs addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&_).
assert(TxRange:Yow tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(YfvB optional s bs pl rows n bo arr tx log builder msg fence first addr
Ms _ _ _ s t ret(reached_root _ _)Live Key Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32)
(Yx row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row
(proj1 Ready)Heap Slot Linked);lia.
- intros u v value Witness Ready Read.
pose proof(Yn _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
exact(YddM input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.

Import QaH QJI Qaq.

Theorem YfvD input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start optional s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock t ->
R s ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->
(forall u hp row,R u ->Yo u hp ->Yan u tx 8(Yx row) ->
YaP u hp row ->Yau row=20 ->YMI u hp row addr) ->
(forall u hp row,reached optional s(Yh guestFn_record_pre_state_read)u ->
R u ->Yo u hp ->Yan u bs 72(Yx row) ->
YaP u hp row ->Yau row=20 ->YMI u hp row addr) ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
R t/\forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
refine(YfvA optional s bs pl rows n bo arr tx log builder msg fence first addr
(YB msg 176)Ms TxKey BlockKey _ _ s t ret(reached_root _ _)Live Key Run).
- intros u Ready a Cell.
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&_).
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|].
unfold YB in*;lia.
- intros u v value Witness Ready Read.
pose proof(Yn _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
exact(YddL input ctxt initial k u v lower
bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
End Qm5.

Module QbLr.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QT QU QHd Qax Qck Qbl Qbx Qdv Qac Qaf Qao QJ QcP QN Qam.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation account:= (Yh guestFn_get_account).
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation get_optional:= (strlit "get_account_optional").

Local Definition YfvE f b key(p:prog 64):bool:=
match p with DecCall x One n[Var Local k]_=>
bool_decide(x=b) &&bool_decide(n=f) &&bool_decide(k=key)
|_=>false end.

Local Definition sender_site:=YfvE get(strlit "s") (strlit "sender").
Local Definition recipient_site:=YfvE get(strlit "r") (strlit "recipient").

Local Definition YfvF(p:prog 64):bool:=
YfvE get_optional(strlit "a") (strlit "addr")p&&
match p with DecCall _ _ _ _(Seq(If _ call _) (panLang.Return _)) =>
invokes_name(strlit "acct_empty")call
|_=>false end.

Local Definition YfvG(p:prog 64):bool:=
match p with Seq(panLang.Call _ f[panLang.Load One(Op asm.Add[Var Global x;Const off]);Var Local k;Const one])
(DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global y;Const next]);_]_) =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&
bool_decide(y=strlit "ts") &&bool_decide(next=n2w 16) &&
bool_decide(x=strlit "ts") &&bool_decide(off=n2w 8) &&
bool_decide(k=strlit "addr") &&bool_decide(one=n2w 1)
|_=>false end.

Local Definition transfer_names:=Eval vm_compute in call_closure 5000[](Qdv.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition YfvH p:=
(invokes_name get_optional p&&negb(YfvF p)) ||
(invokes_name get p&&negb(sender_site p||recipient_site p)).

Local Definition sender_tail:=
match move with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.

Local Example read_origins_checked:
YBf YfvG Ymj(fun f=>bool_decide(f=get_optional)) /\
YBf YfvF Ymj(fun f=>bool_decide(f=get)) /\
excludes_site(YhU YfvG Ymj)(fun _=>true)move=true/\
excludes_site(YhU YfvF Ymj)(fun _=>true)move=true/\
forallb(YaG YfvH transfer_callee)(functions guestAst)=true/\
excludes_site YfvH transfer_callee move=true/\
forallb(YaG sender_site transfer_callee)(functions guestAst)=true/\
excludes_site sender_site transfer_callee sender_tail=true/\
transfer_callee get=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example sender_binding:move=DecCall(strlit "s")One get[Var Local(strlit "sender")]sender_tail.
Proof. reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[transfer_callee].

Local Lemma YfvI f site args:YN site f args ->invokes_name f site=true.
Proof.
destruct site;cbn[YN];try contradiction;intros[->_];apply bool_decide_spec;reflexivity.
Qed.

Local Lemma YfvJ f b key p args:
YfvE f b key p=true ->YN p f args ->
exists tail,p=DecCall b One f[Var Local key]tail/\args=[Var Local key].
Proof.
destruct p;try discriminate;destruct s;try discriminate.
destruct l as[|e[|? es]];try discriminate.
all:destruct e;try discriminate;destruct v;try discriminate.
cbn[YfvE YN];intros Pass[-> <-].
apply andb_true_iff in Pass as[Left Key];apply andb_true_iff in Left as[Bind _].
apply bool_decide_spec in Bind;apply bool_decide_spec in Key;subst.
eexists;split;reflexivity.
Qed.

Local Lemma YfvK {F}(en caller:state 64 F)site:
code en=Yi ->reached move en site caller ->sender_site site=true ->site=move/\caller=en.
Proof.
intros Code Visit Mark.
destruct read_origins_checked as(_&_&_&_&_&_&Closed&Tail&Get).
destruct(Ya2 _ _ _ _ Visit)as[(-> & ->)|(? & ? &Step&Rest)];[auto|].
rewrite sender_binding in Step;inversion Step;subst.
- match goal with Entry:QJ.entry_call en get _ _ _ _|-_=>
pose proof(Yeq _ _ Closed _ _ _ _ _ _ Code Entry Get)as Safe
end.
pose proof(YaT _ _ Closed _ _ _ _(Yfb _ _ _ _ Code Step)Safe Rest)as No;congruence.
- pose proof(YaT _ _ Closed _ _ _ _(Yfb _ _ _ _ Code Step)Tail Rest)as No;congruence.
Qed.

Theorem YfvL {F}(en on:state 64 F)p:
code en=Yi ->reached move en p on ->YfvF p=true ->
exists site caller args ls rt,reached move en site caller/\YN site get args/\
QJ.entry_call caller get args account ls rt/\p=account/\on=set_locals ls(dec_clock caller) /\
((caller=en/\args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail/\args=[Var Local(strlit "recipient")]).
Proof.
intros Code AtOp Wrapper;destruct read_origins_checked as(_& (DeclGet&ParentsGet) &_&RootGet&NoBad&NoRootBad&_).
destruct(Yf8 YfvF Ymj(fun f=>bool_decide(f=get))DeclGet ParentsGet
move en on p Code RootGet eq_refl AtOp Wrapper)
as(site&caller&AtRead&_& [Off|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Decl:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs&E&Lookup&Tick).
pose proof(Yai caller _ _ _ _ _ _ _ _(YP _ _ Code _ _ AtRead)Decl Lookup)as ->.
do 5 eexists;repeat first[eassumption|reflexivity|split].
pose proof(YaT _ _ NoBad _ _ _ _ Code NoRootBad AtRead)as Safe.
unfold YfvH in Safe;rewrite(YfvI _ _ _ Call)in Safe.
destruct(sender_site site)eqn:Sender.
- destruct(YfvK en caller site Code AtRead Sender)as(_& ->).
destruct(YfvJ _ _ _ _ _ Sender Call)as(_&_& ->);left;auto.
- assert(Recipient:recipient_site site=true)
by(destruct(recipient_site site);[reflexivity|apply orb_false_iff in Safe as[_ Bad];discriminate Bad]).
right;exact(YfvJ _ _ _ _ _ Recipient Call).
Qed.

Theorem YfvM {F}(en seen:state 64 F):
code en=Yi ->reached move en optional seen ->
exists site caller args ls rt op_ls op_rt,
reached move en site caller/\
YN site get args/\
QJ.entry_call caller get args account ls rt/\
QJ.entry_call(set_locals ls(dec_clock caller))get_optional
[Var Local(strlit "addr")]optional op_ls op_rt/\
seen=set_locals op_ls(dec_clock(set_locals ls(dec_clock caller))) /\
((caller=en/\ args=[Var Local(strlit "sender")]) \/
exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail/\
args=[Var Local(strlit "recipient")]).
Proof.
intros Code Visit.
destruct read_origins_checked as((DeclOp&ParentsOp) & (DeclGet&ParentsGet) &
RootOp&RootGet&NoBad&NoRootBad&_).
destruct(Yf8 YfvG Ymj(fun f=>bool_decide(f=get_optional))DeclOp ParentsOp
move en seen optional Code RootOp eq_refl Visit eq_refl)
as(p&on&AtOp&_& [Off|(f&xs&ols&ort&Name&CallOp&EnterOp& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
pose proof(YaT _ _ NoBad _ _ _ _ Code NoRootBad AtOp)as Form.
unfold YfvH in Form;rewrite(YfvI _ _ _ CallOp)in Form.
assert(Wrapper:YfvF p=true).
{ destruct(YfvF p);[reflexivity|discriminate Form]. }
assert(Operands:xs=[Var Local(strlit "addr")]).
{ assert(Mark:YfvE get_optional(strlit "a")(strlit "addr")p=true).
{ unfold YfvF in Wrapper;apply andb_true_iff in Wrapper;tauto. }
destruct(YfvJ _ _ _ _ _ Mark CallOp)as(_&_&Args);exact Args.
}
subst xs.
destruct(YfvL en on p Code AtOp Wrapper)as(site&caller&args&ls&rt&AtRead&Call&Entry& -> & -> &Role).
do 7 eexists;repeat first[eassumption|reflexivity|split].
Qed.
End QbLr.

Module QbLs.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QPJ QagM QT QQ Qe8 Qab QdW Qgr QJ Qbw Qbj QaI QN Qad Qam Qae.

Open Scope N_scope.

Local Abbreviation copy_body:= (Yh guestFn_acct_copy).




Local Example copy_decl:
FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
YeH(strlit "acct_copy")=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbLs.

Module QbLt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbLs QPD QT QU Qax Qan QQ Qdv Qe8 Qab QdW Qgr Qaf Qao QJ Qbw Q45 QaI QN QaAA Qair Qaa QG Qam.

Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation account_body:= (Yh guestFn_get_account).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Definition YfvN:=Eval vm_compute in call_closure 5000[](Qdv.callees move_body).
Local Definition YfvO f:=existsb(fun k=>bool_decide(k=f))YfvN.

Local Example recipient_binding_checked:
forallb(YaG Ydcd YfvO)(functions guestAst)=true/\
scoped_slot(strlit "recipient")Ydcd YfvO move_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YfvP {F}(en caller:state 64 F)site key:
code en=Yi ->reached move_body en site caller ->Ydcd site=true ->
Ya en(strlit "recipient")key ->Ya caller(strlit "recipient")key.
Proof.
intros Code Visit Mark Key;unfold Ya.
rewrite(YbQg(strlit "recipient")Ydcd YfvO
(proj1 recipient_binding_checked)move_body(proj2 recipient_binding_checked)en caller site Code Visit Mark).
exact Key.
Qed.




Local Opaque evaluate.
End QbLt.

Module Q1R.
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
Import QT QU QnT Qac Qaf QJ Qgr QO4 QM8 Qbj QaI QN QbLr QbLt.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation account:= (Yh guestFn_get_account).
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation get_optional:= (strlit "get_account_optional").

Local Example read_declarations:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\
FLOOKUP Yi get_optional=Some([(strlit "addr",One)],(optional,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque Yi.

Local Lemma YfvQ {F}(s:state 64 F)f body read_key key ls rt:
code s=Yi ->
FLOOKUP Yi f=Some([(strlit "addr",One)],(body,One)) ->
Ya s read_key key ->QJ.entry_call s f[Var Local read_key]body ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Decl Key(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Theorem YfvR {F}(en seen:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender:
let R:=fun s=>Yam s bs pl rows n bo arr tx log builder msg fence first in
code en=Yi ->reached move en optional seen ->
Ya en(strlit "sender")sender ->R en ->account_key_phase true en tx sender ->
(forall caller tail,reached move en(DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail)caller ->
exists key,Ya caller(strlit "recipient")key/\R caller/\account_key_phase true caller tx key) ->
exists key,R seen/\account_key_phase true seen tx key/\Ya seen(strlit "addr")key.
Proof.
intros R Code Visit Sender Start SenderPhase Recipient.
destruct(YfvM en seen Code Visit)as
(site&caller&args&ls&rt&op_ls&op_rt&At&Called&Entry&Read& -> &Role).
assert(C:code caller=Yi)by exact(YP _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in*.
set(s:=set_locals op_ls(dec_clock a))in*.
assert(Same:Yl s=Yl caller)by reflexivity.
assert(Ca:code a=Yi)by exact C.
assert(Handoff:forall operand key,Ya caller operand key ->
QJ.entry_call caller get[Var Local operand]account ls rt ->
R caller ->account_key_phase true caller tx key ->
R s/\account_key_phase true s tx key/\Ya s(strlit "addr")key).
{ intros operand key Key Call Tables Phase;split.
- exact(Ycl caller s bs pl rows n bo arr tx log builder msg fence first Same Tables).
- split.
+destruct Phase as[(Linked&Lo&Hi)|Heap].
*left;exact(conj(Y2f caller s tx Same Linked)(conj Lo Hi)).
*right;exact(YJY true caller s tx key Same Heap).
+
exact(YfvQ a get_optional optional(strlit "addr")key op_ls op_rt
Ca(proj2 read_declarations)
(YfvQ caller get account operand key ls rt C(proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail& -> & ->)].
- exists sender;exact(Handoff(strlit "sender")sender Sender Entry Start SenderPhase).
- destruct(Recipient caller tail At)as(key&Addr&Tables&Phase).
exists key;exact(Handoff(strlit "recipient")key Addr Entry Tables Phase).
Qed.

Theorem YQ9 {F}(en seen:state 64 F)sender recipient:
code en=Yi ->reached move en account seen ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(YfvL en seen account Code Visit eq_refl)as(site&caller&args&ls&rt&At&Here&Enter&_& -> &Role).
destruct Role as[(-> & ->)|(tail& -> & ->)].
- left;exact(YfvQ en get account(strlit "sender")sender ls rt Code(proj1 read_declarations)Sender Enter).
- right;exact(YfvQ caller get account(strlit "recipient")recipient ls rt(YP _ _ Code _ _ At)(proj1 read_declarations)
(YfvP en caller _ recipient Code At eq_refl Recipient)Enter).
Qed.

Theorem YfvS {F}(en seen:state 64 F)sender recipient:
code en=Yi ->reached move en optional seen ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(YfvM en seen Code Visit)as
(site&caller&args&ls&rt&op_ls&op_rt&At&Called&Entry&Read& -> &Role).
assert(C:code caller=Yi)by exact(YP _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in*.
assert(Ca:code a=Yi)by exact C.
assert(Handoff:forall operand key,Ya caller operand key ->
QJ.entry_call caller get[Var Local operand]account ls rt ->
Ya(set_locals op_ls(dec_clock a))(strlit "addr")key).
{ intros operand key Key Call.
exact(YfvQ a get_optional optional(strlit "addr")key op_ls op_rt
Ca(proj2 read_declarations)
(YfvQ caller get account operand key ls rt C(proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail& -> & ->)].
- left;exact(Handoff(strlit "sender")sender Sender Entry).
- right;apply(Handoff(strlit "recipient")recipient);[|exact Entry].
exact(YfvP en caller _ recipient Code At eq_refl Recipient).
Qed.
End Q1R.

Module QbLu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R.

Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate.

Theorem YfvT input ctxt initial k en fin outcome lower site args
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
YN site get args ->YcE move en R site get args.
Proof.
intros D start R Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Here s body ls rt r t At Live Enter Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct(YcF s t get args body ls rt r Code(proj2 get_declaration)Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached move en account z).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
refine(Yf5n input ctxt initial k move en z t ret bs pl rows n bo arr tx log builder msg fence first
D Root Entered
(Yel s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)
Sponge _ Run).
intros u v value Visit Ready Read.
destruct(YfvS en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(YfvC input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first sender D(Yn _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge From SenderRange Read).
- exact(YfvC input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first recipient D(Yn _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge To RecipientRange Read).
Qed.

Theorem YfvU input ctxt initial k en fin outcome lower site caller
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached move en site caller ->Ydcf site=true ->R caller.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer
Before After Log Cap At Mark.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&_).
assert(Range:forall addr,YcL bs addr ->Yow tx addr).
{ intros addr[Older|High];[left;lia|right;exact High]. }
exact(Yfv1 en caller site bs pl rows n bo arr tx log builder msg fence first sender recipient
(path_mapped _ _ _ _ Map Root)Live Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)
Order Buffer Before After Log Cap
(fun p args Here=>YfvT input ctxt initial k en fin outcome lower p args
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Here)At Mark).
Qed.
End QbLu.

Module QbLv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R.

Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Import QbLu QnT QeI QM8 QO4 Qaij Qte QaA Qee QaQ Qgr QaH Qa5 Qaq Qad QbLt QaI Qas.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Lemma YfvV {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
YcL bs addr ->account_key_phase true s tx addr.
Proof.
intros(Layout& (Read&_) &Floor&Links) [Older|High];[right|left;exact(conj Read High)].
pose proof Layout as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
destruct Read as(hp&row&H&Slot&Ready&Width).
exists hp,row;refine(conj H(conj Slot(conj Ready(conj Width _)))).
unfold YdcD,Y69,YdCm;left;rewrite Width.
pose proof(Floor(Build_record_table 8 20 24 32)(Yx row)
(or_introl eq_refl)(proj2 Slot))as Sep;clear - Older BsTx Sep;lia.
Qed.
Theorem YfvW input ctxt initial k en fin outcome lower seen
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
reached move en(Yh guestFn_get_account_optional)seen ->
exists addr,Yam seen bs pl rows n bo arr tx log builder msg fence first/\
account_key_phase true seen tx addr/\Ya seen(strlit "addr")addr.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Visit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(YP _ _(proj1 Map)_ _ Root)as Code.
apply(YfvR en seen bs pl rows n bo arr tx log builder msg fence first sender Code Visit Sender
(proj1 Live)(YfvV en bs pl rows n bo arr tx log builder msg fence first sender Live SenderRange)).
intros caller tail At;exists recipient.
split;[exact(YfvP en caller _ recipient Code At eq_refl Recipient)|].
pose proof(YfvU input ctxt initial k en fin outcome lower _ caller
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Live Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap At eq_refl)as Ready.
exact(conj(proj1 Ready)(YfvV caller bs pl rows n bo arr tx log builder msg fence first recipient Ready RecipientRange)).
Qed.
End QbLv.

Module QbLw.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QagL QT QCB QU QbLn Q7e QaC QQb QaN QQ Qa8 Qab Qe6 QdW Qag Q45 Qaf Qao QJ Qbw Qaa QN QdF Qaz Qby Qam.

Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target Ydcd[]move=Some receiver_balance_suffix/\
Ydcd receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import QagM QbLl Qair Qaiq Qbp Qad Qae QcR Qe8 QaU.
Import alignment.
Local Example move_writer_decls:
FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
YeH(strlit "acct_copy")=true/\YeH(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QjP Qac.
Local Opaque Yi.
Theorem YfvX {F}(en t:state 64 F)(R:state 64 F->Prop)ret:
mapped en ->R en ->
(forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
(forall p args,YN p getter args ->YcE move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check&Mark&Call).
destruct(YgF _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s&last&Path&Found&_&Suffix).
assert(Live:R s).
{ refine(Ydcm en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>YddG en pre R M Init Same Read At)as Before.
destruct(YddH en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YQ _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcF x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfuo u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdVk u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yz<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YQ _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+destruct(YcF x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(YbK _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Yfv2 s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yy F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(Yn _ _ _ _ _ _ Found At)). }
destruct(YjO _ _ _ _ _ Path _ _ Suffix)as(done&Back&Frame);rewrite Run in Back;injection Back as<-.
exact(Same last t(f_equal(@Yy F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End QbLw.

Module Q98.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R.

Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import QbLu QbLv QbLw Qu4 QcR QnT QbK4 QbT Qcw Qag Qac.
Import Parameters.
Theorem YfvY input ctxt initial k en fin value lower a
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
YcL bs sender ->YcL bs recipient ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
scratchStart<=w2n a ->YSj move en a ->R fin/\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ memory x a=memory en a).
assert(Range:forall addr,YcL bs addr ->Yow tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YfvX en fin P value M(conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Word);split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+now rewrite(f_equal fst Same:memory y=memory x).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Word)Frame Upper _ _;split.
+exact(Yr0 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+now rewrite(Upper a High).
- intros site args Here x body ls rt r y At(Tables&Word)Enter Run Flow;split.
+exact(YfvT input ctxt initial k en fin _ lower site args bs pl rows n bo arr tx log builder msg fence first
sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here x body ls rt r y At Tables Enter Run Flow).
+pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcF x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
assert(Optional:YfqD move en a).
{ intros u last rv Seen Read.
destruct(YfvW input ctxt initial k en fin _ lower u bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Seen)
as(key&Ready&Phase&Addr).
exact(Yf5W move en u last key rv a bs pl rows n bo arr tx log builder msg fence first
M Seen Ready Phase Addr High Witness Read). }
exact(eq_trans(YfqE input ctxt initial k move en(set_locals ls(dec_clock x))y v a D Root Optional
(YbK _ _ _ _ _ _ _ _ _ At Here Enter)High Run)Word).
- intros u last rv Seen(Ready&Word)Run.
destruct(Yfuz en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
exact(conj New(eq_trans(Upper a High)Word)).
Qed.
End Q98.

Module QzM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY QT QU QQ Qab QdG Q4y Qag Qaf Qao QJ QN.

Local Lemma YfvZ {F}(s:state 64 F)msg offset value:
Ya s(strlit "msg")msg ->memaddrs s(msg+n2w offset)%w ->
Yj s msg offset=panSem.Word value ->
eval s(panLang.Load One(increment(strlit "msg")(n2w offset)))=Some(ValWord value).
Proof.
intros Msg Domain Cell.
cbn[eval];rewrite(Ybd _ _ _ _ Msg);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[|contradiction].
unfold Yj in Cell;rewrite Cell;reflexivity.
Qed.

Local Example prologue_move_decl:
exists amount,FLOOKUP Yi(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(Yh guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem Y7U {F}(en caller:state 64 F)site args body ls rt ev msg from dst:
mapped en ->reached prologue en site caller ->YN site(strlit "move_ether")args ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->
Yj en ev 112=panSem.Word msg ->
memaddrs en(msg+n2w 16)%w ->Yj en msg 16=panSem.Word from ->
memaddrs en(msg+n2w 32)%w ->Yj en msg 32=panSem.Word dst ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
let entry:=set_locals ls(dec_clock caller)in
body=Yh guestFn_move_ether/\Yy entry=Yy en/\
Ya entry(strlit "sender")from/\Ya entry(strlit "recipient")dst.
Proof.
intros Map At Called Ev Domain Msg FromDomain Sender ToDomain Recipient Enter entry.
pose proof(path_mapped _ _ _ _ Map At)as Mc.
pose proof(YdcT en caller site args(proj1 Map)At Called)as Same.
pose proof(YdcW en caller site args(proj1 Map)At Called)as ->.
assert(Loc:Ya caller(strlit "msg")msg).
{ exact(Ydcb en caller site _ msg(proj1 Map)At Called
(YWs _ _ _ Ev Domain Msg)). }
assert(Dom:memaddrs caller=memaddrs en)by(rewrite(proj2 Mc),(proj2 Map);reflexivity).
assert(Mem:memory caller=memory en)by exact(f_equal fst Same).
assert(A:eval caller(panLang.Load One(increment(strlit "msg")(n2w 16)))=Some(ValWord from)).
{ apply(YfvZ _ msg 16);[exact Loc|now rewrite Dom|unfold Yj;now rewrite Mem]. }
assert(B:eval caller(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord dst)).
{ apply(YfvZ _ msg 32);[exact Loc|now rewrite Dom|unfold Yj;now rewrite Mem]. }
destruct Enter as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite A,B in Args.
destruct(eval caller(Var Local(strlit "v")))as[value|]in Args;[injection Args as<-|discriminate].
destruct prologue_move_decl as(amount&Decl).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end.
2:discriminate Lookup.
injection Lookup as<- <- _.
split;[reflexivity|split;[exact Same|]].
unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End QzM.

Module QAU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qkh Qcw QT Qda Qcv Qax Qiq QbN QiY Qbl QkS QcT QQ Qdv Qaw QfM QdG Qaf QJ QN Qmr QNf QG QjX Qae.

Open Scope N_scope.

Import QaqZ.

Import Qde Qau QaEp Qaj Qt1 QcB Qai QZA Qaa.

Theorem Yfva input ctxt initial k en s t value a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start prologue en ->
reached prologue en after_block_read s ->scratchStart<=w2n a ->
Yd7(w2n a)(globals en) ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR _ _ _ D)]).
pose proof(YP _ _(proj1 Map)_ _ Pro)as Code.
pose proof(Qau.Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Pro Read)as Visit.
destruct(Ye0a en s(w2n a)Code Order Read)as(fp&sp&Fp&Sp&Range).
destruct(Ye0b start s Map Base Visit)as(hp&Heap&_&Fit&_).
destruct nibble_global_sources as(Only&Observe&Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Ybnq YOy 64 Small eq_refl _ _ D)as Init.
destruct(Ybnp YOy 64 Small Only Observe Callees start Map Base Init
after_block_read s Visit)as(buf&Buf&End).
exact(Ye0Z input ctxt initial k s t value buf a hp sp lower D Visit Above
Heap Fit Sp(proj2 Range)Releases Pairs Low Buf ltac:(lia)Run).
Qed.
End QAU.

Module QbLx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA Qbg QY QT QSg Qb06 QU Qax QdI QZ QQ Qdv Qbc Qe8 Qab QdW Qac Qag Qaf Qao QacM QJ Qbw Qoh QaI QTr QN Qaq Qas Qaz Qby QaQ Qad Qam QaW Qae.

Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation sk_make:= (Yh guestFn_sk_make).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem Yfvb {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret off:
mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
off+8<=72 ->Yj t tx off=Yj s tx off.
Proof.
intros Map Layout Visit Run Fit.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Hi0&Bs&Tx&Fence&Msg&First&Block&Ts&_&_&_&_&_&Bounds).
destruct(Y0H en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(YyS s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Own:YS bs pl rows n bo arr tx log builder fence first tx 72).
{ left;right;split;reflexivity. }
destruct(Bounds tx 72 Own)as(Low&Width&End).
subst tab;unfold Yj.
apply(Ykj s t hp row key(n2w 1)ret Ready Hp Hi
(path_mapped _ _ _ _ Map Visit)T K V Run tx 72);try assumption.
- exact(proj1(Yfg _ _)Apart tx 72 Own).
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qdv.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(YaG Y9f in_clear)(functions guestAst)=true/\
reached_prefix_check Y9f in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.

Theorem Yfvc {F}(en s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first:
mapped en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->
w2n(YE bs)+64<=w2n tx ->
(forall z,reached clear_storage en table_set z ->
Yam z bs pl rows n bo arr tx log builder msg fence first) ->
(forall z,reached clear_storage en sk_make z ->
FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))) ->
reached clear_storage en journal_del s ->
Yj s tx 32=Yj en tx 32.
Proof.
intros Map Layout Buffer Tables Key Visit.
assert(TxFit:w2n tx+72<=dimword 64).
{ destruct Layout as(hp&xs&ys&zs&Ptr&Align&Hi&Bs&Tx&Fence&Msg&First&_).
pose proof(w2n_lt hp);lia. }
destruct(Yed6 en s(proj1 Map)Visit)
as(site&caller&At&Mark&Entry).
set(P:=fun z:state 64 F=>Yj z tx 32=Yj en tx 32).
assert(Same:forall u v,Yy v=Yy u ->P u ->P v).
{ intros u v Data Old;unfold P,Yj in*;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed&Check).
assert(Before:P caller).
{ refine(reached_prefix_sound Y9f in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en site caller(proj1 Map)(reached_root _ _)eq_refl At Mark).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(Ydk _(@YbQ F 10)p Good u v out
(YP _ _(proj1 Map)_ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(YP _ _(proj1 Map)_ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in*.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs&Args&Lookup&Tick).
destruct clear_prefix_decls as(SetDecl&KeyDecl&SetQuiet&KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+rewrite Code in Lookup;refine(Same u v _ Live).
exact(@YbQ F 10 f Pure vs body ls rt Lookup z v out Code Run).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(YcF u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(ret& ->).
pose proof(Yai u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
unfold P;rewrite(Yfvb en z v bs pl rows n bo arr tx
log builder msg fence first ret 32 Map(Tables z AtBody)AtBody Run ltac:(lia));exact Live.
+unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(YcF u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(ret& ->).
pose proof(Yai u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(Yjp z v(YE bs)ret Code(Key z AtBody)
ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
unfold P,Yj;rewrite Words.
*exact Live.
*right;rewrite Yq by lia;lia. }
change(Yj(Yl s)tx 32=Yj en tx 32);rewrite Entry;exact Before.
Qed.
End QbLx.

Module QbLy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu QJ Qac Qag Qbg Qaf QN QT.

Open Scope N_scope.

Local Definition set_body:=Yh guestFn_set_account.
Local Definition delete_storage_body:=Yh guestFn_destroy_storage.
Local Definition destroy_body:=Yh guestFn_destroy_account.
Local Definition commit_body:=Yh guestFn_modify_state_commit.

Local Definition account_writes f:bool:=
bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=
account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.

Local Example commit_control_checked:
checked_frame_control(fun _=>false)account_writes destroy_body=true/\
checked_frame_control(fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_leaf_declarations:
FLOOKUP Yi(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP Yi(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi evaluate.

Definition Yfvd {F} root(start:state 64 F)a:Prop:=
forall body s t value,
(body=set_body \/body=delete_storage_body) ->reached root start body s ->
evaluate(body,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.

Theorem Yfve {F} root(start s t:state 64 F)a ret:
code start=Yi ->Yfvd root start a ->
reached root start commit_body s ->evaluate(commit_body,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code Writes Visit Run.
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_leaf_declarations as(SetDecl&StorageDecl&DestroyDecl).
assert(Leaf:Yxc root start P account_writes).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold account_writes in Allowed;apply orb_true_iff in Allowed as[Name|Name];
apply bool_decide_spec in Name;subst f;unfold lookup_code in Lookup;
[rewrite SetDecl in Lookup|rewrite StorageDecl in Lookup];
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup|injection Lookup as<- _ _|discriminate Lookup];
unfold P in*;change(memory v a=memory s a).
- rewrite(Writes _ _ _ _(or_introl eq_refl)At Eval);exact Before.
- rewrite(Writes _ _ _ _(or_intror eq_refl)At Eval);exact Before. }
assert(Commit:Yxc root start P commit_calls).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold commit_calls in Allowed;repeat rewrite orb_true_iff in Allowed;destruct Allowed as[[LeafName|Destroy]|Pure].
- exact(Leaf _ _ _ _ _ LeafName Lookup _ _ _ At Eval Before).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite DestroyDecl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(YLm root start P Code(fun _=>false)account_writes Leaf
ltac:(intros p No;discriminate No)destroy_body(proj1 commit_control_checked)
u v _ At Eval Logic.I Before).
- pose proof(YP _ _ Code _ _ At)as Cu.
pose proof(YbQ 8 f Pure vs body ls rt Lookup u v _ Cu Eval)as Same.
unfold P in*;change(memory v a=memory s a).
pose proof(f_equal fst Same)as Mem;change(memory v=memory u)in Mem;rewrite Mem;exact Before. }
exact(YLm root start P Code(fun _=>false)commit_calls Commit
ltac:(intros p No;discriminate No)commit_body(proj2 commit_control_checked)
s t _ Visit Run Logic.I eq_refl).
Qed.

Import SourceSemantics Parameters.
Import QG Qau QQ Qaj Qab Qby QwF Qbu Qam Qaa.




















Local Transparent Yi.
End QbLy.

Module QbLz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbg QY QT QbKq QbLW QbLx QU QdI QaC QQ Qbc Qab Qac Qag Qaf QJ Qeu QaI Qaa QN Qaz Qby Qam QbLy Qae.

Open Scope N_scope.

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation set_account:= (Yh guestFn_set_account).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation journal_set:= (Yh guestFn_jset).
Local Abbreviation Yuk:= (Yh guestFn_sk_make).

Definition Yfvf {F}(s:state 64 F)log:Prop:=
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)).

Definition Yfvg {F}(s:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
R s/\(forall z,reached clear_storage s table_set z ->R z) /\
(forall z,reached clear_storage s Yuk z ->
FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))) /\
(forall z,reached clear_storage s journal_del z ->R z/\Yfvf z log).

Local Definition is_mark f:=bool_decide(f=strlit "htab_set").
Local Definition is_key f:=bool_decide(f=strlit "sk_make").
Local Definition Yfvh f:=bool_decide(f=strlit "jdel").
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Definition clear_callee f:=arithmetic_reader 10 f||is_mark f||is_key f||Yfvh f.

Local Example commit_high_control:
checked_frame_control(fun _=>false)clear_callee clear_storage=true/\
checked_frame_control(fun _=>false)is_jset set_account=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_high_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yuk,One)) /\
FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)) /\
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(journal_set,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.

Theorem Yfvi {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>Yam state bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Yfvg s R bs log ->w2n bs+80<=w2n log ->
w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros R Map(Layout&Marks&Key&Deletes)Before After Buffer High Run.
pose proof Layout as(hp&xs&ys&zs&H&Al&Hi&Bs&Tx&Fence&Msg&First&_&Ts&_).
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_high_decls as(SetDecl&KeyDecl&DeleteDecl&_).
assert(Callees:Yxc clear_storage s P clear_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Keep.
unfold clear_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|Mark]|Make]|Delete].
- pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
pose proof(@YbQ F 10 f Pure vs body ls sh Lookup u v _ Code Eval)as Same.
change(memory v a=memory s a);rewrite(f_equal fst Same:memory v=memory u);exact Keep.
- unfold is_mark in Mark;apply bool_decide_spec in Mark;subst f.
unfold lookup_code in Lookup;rewrite SetDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as<- _ _|discriminate Lookup].
change(memory v a=memory s a).
rewrite(YfuE s u v bs pl rows n bo arr tx log builder msg
fence first value a Map(Marks u Visit)Visit Eval High);exact Keep.
- unfold is_key in Make;apply bool_decide_spec in Make;subst f.
unfold lookup_code in Lookup;rewrite KeyDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as<- _ _|discriminate Lookup].
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
destruct(Yjp u v(YE bs)value Code(Key u Visit)
ltac:(pose proof(w2n_lt hp);lia)Eval)as(_&Words).
change(memory v a=memory s a);rewrite Words;[exact Keep|right;change scratchStart with(w2n Yz)in High;lia].
- unfold Yfvh in Delete;apply bool_decide_spec in Delete;subst f.
unfold lookup_code in Lookup;rewrite DeleteDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as<- _ _|discriminate Lookup].
destruct(Deletes u Visit)as(Tables&Log&Cap).
pose proof(Yfvc s u bs pl rows n bo arr tx log builder msg fence first
Map Layout Buffer Marks Key Visit)as Outer.
change(memory v a=memory s a).
rewrite(YfuF s u v bs pl rows n bo arr tx log builder msg
fence first value a Map Tables Ts Outer Before After Log Cap Visit Eval High);exact Keep. }
exact(YLm clear_storage s P(proj1 Map)(fun _=>false)clear_callee
Callees ltac:(intros p No;discriminate No)clear_storage(proj1 commit_high_control)
s t _(reached_root _ _)Run Logic.I eq_refl).
Qed.

Definition Yfvj {F}(en:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
(forall u,reached commit en journal_set u ->R u/\Yfvf u log) /\
(forall u,reached commit en clear_storage u ->Yfvg u R bs log).

Theorem Yfvk {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>Yam state bs pl rows n bo arr tx log builder msg fence first in
mapped en ->Yfvj en R bs log ->w2n bs+80<=w2n log ->
w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros R Map(Journal&Clear)Before After Buffer High Run.
refine(Yfve commit en en t a ret(proj1 Map)_(reached_root _ _)Run).
intros body u v value[->| ->]Visit Eval.
- set(P:=fun z:state 64 F=>memory z a=memory u a).
assert(Setter:Yxc set_account u P is_jset).
{ intros f vs p ls rt Allowed Lookup s z rv At Run' Keep.
unfold is_jset in Allowed;apply bool_decide_spec in Allowed;subst f.
unfold lookup_code in Lookup;rewrite(proj2(proj2(proj2 commit_high_decls)))in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as<- _ _|discriminate Lookup].
pose proof(Yn _ _ _ _ _ _ Visit At)as Within.
destruct(Journal s Within)as(Tables&Log&Cap).
change(memory z a=memory u a).
rewrite(YfsG en s z bs pl rows n bo arr tx log builder msg fence
first rv a Map Tables Before After Log Cap Within Run' High);exact Keep. }
exact(YLm set_account u P(YP _ _(proj1 Map)_ _ Visit)
(fun _=>false)is_jset Setter ltac:(intros p No;discriminate No)set_account(proj2 commit_high_control)
u v _(reached_root _ _)Eval Logic.I eq_refl).
- exact(Yfvi u v bs pl rows n bo arr tx log builder msg fence
first value a(path_mapped _ _ _ _ Map Visit)(Clear u Visit)Before After Buffer High Eval).
Qed.
End QbLz.

Module Qew.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcw QT Qda QU Qaj QbLz QaC QQ QbT QbAQ QnT Qab Qai Qj4 QdG QAU Qaf Qao QJ QaI Qaz Qaa QN QG Qam QbK4.

Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).

Definition Yfvl {F}(en:state 64 F):Prop:=
(forall s t value,
reached move_body en commit s ->
evaluate(commit,s)=(Some(panSem.Return value),t) ->
exists bs pl rows n bo arr tx log builder msg fence first,
Yfvj s
(fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first)bs log/\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\w2n(YE bs)+64<=w2n tx) /\
(forall s t value,
reached move_body en optional_body s ->
evaluate(optional_body,s)=(Some(panSem.Return value),t) ->
exists key bs pl rows n bo arr tx log builder msg fence first,
Yam s bs pl rows n bo arr tx log builder msg fence first/\
account_key_phase true s tx key/\Ya s(strlit "addr")key).

Definition Yfvm {F}(en:state 64 F):Prop:=
forall move,reached prologue en move_body move ->Yfvl move.

Local Example prologue_move_decl:
exists amount,FLOOKUP Yi(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],(move_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem Yfvn input ctxt initial k en r fin a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->
lower<=clock fin ->scratchStart<=w2n a ->Yd7(w2n a)(globals en) ->
Yfvm en ->
YfCf start en a.
Proof.
intros D start Earlier Saved Pro Whole Low Above Order Rows site s args body ls rt At Called Entry Global.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR _ _ _ D)]).
pose proof(YP _ _(proj1 Map)_ _ Pro)as Code.
destruct prologue_move_decl as(amount&Decl).
pose proof Entry as(vs&Args&Look&Tick).
pose proof(Yai s _ _ _ _ _ _ _ _(YP _ _ Code _ _ At)Decl Look)as ->.
set(move:=set_locals ls(dec_clock s))in*.
assert(Within:reached prologue en move_body move).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(path_mapped _ _ _ _ Map Global)as Mm.
destruct(Rows move Within)as(Commit&Optional).
assert(Witness:YSj move_body move a).
{ intros u v value Visit Run.
pose proof(Yn _ _ _ _ _ _ Within Visit)as Actual.
pose proof(Ya6 _ _ _ _ _ _ _ _ Actual Whole Run)as Time.
exact(Yfva input ctxt initial k en u v value a lower
D Earlier Saved ltac:(lia)Pro Actual Above Order Run). }
intros fn u v value[->| ->]Visit Run.
- refine(YfqE input ctxt initial k move_body move u v value a
D Global _ Visit Above Run).
intros entry last result ReadAt Eval.
destruct(Optional entry last result ReadAt Eval)
as(key&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Tables&Phase&Addr).
exact(Yf5W move_body move entry last key result a bs pl rows n bo arr tx
log builder msg fence first Mm ReadAt Tables Phase Addr Above Witness Eval).
- destruct(Commit u v value Visit Run)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Layout&Before&After&Buffer).
exact(Yfvk u v bs pl rows n bo arr tx log builder msg fence
first value a(path_mapped _ _ _ _ Mm Visit)Layout Before After Buffer Above Run).
Qed.
End Qew.

Module Q9U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qax Qak Qdh Qbl Qdv Qaw Qj4 QdG Qaf Qao QJ QbH QN.

Open Scope N_scope.

Local Definition move_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qdv.callees Ykh).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_move_away_from_transfer_branch:
forallb(YaG move_site dispatch_name)(functions guestAst)=true/\
excludes_site move_site dispatch_name Ykh=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(Yba(strlit "ev")112)(Seq YuK Ykh)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match YuK with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
YuK=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate Yi.

Local Lemma zero_transfer_guard {F}(en:state 64 F)msg:
memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->
eval(YCK en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=YCK en msg).
pose proof(Ybd s(strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(YKW s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))
with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0)then n2w 1 else n2w 0))
|_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.

Theorem Yfvo {F}(en caller:state 64 F)site args ev msg:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->
reached prologue en site caller ->YN site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:move_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaT move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya2 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YWs en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Yba _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YCK en msg)in*.
destruct(Ya2 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya2 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>
is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;
rewrite Off in Tested;injection Tested as<-
end.
change(reached panLang.Skip s site caller)in After.
pose proof(YaT move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaT move_site dispatch_name Closed Ykh at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Q9U.

Module QbM0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qjy QaqS QjU Qjt Qdk QnP QJJ Qqv QAN Qf8 QCk Qrq QI9 QtT QWM QNJ Qtm QNs QbZ Qap Qd9 QY QbX Qce Qah QQ Qaj Qau Qam Qab Qaa QG QJ Qaf Qao QN QT.

Open Scope N_scope.







Local Example Yfvp:
FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycs,One)).
Proof. vm_compute;reflexivity. Qed.









Import QaEw QiW QaMo Qda QaF6 QU6 Qav Qbu QaU.
End QbM0.

Module Q2z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U.

Open Scope N_scope.

Import QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK QZL Qf8 QQ Qaj Qab Qao Qxv.

Import QkT Qj3 QoB Qj4 Qda.




Definition Yfvq {F}(en:state 64 F):=forall a,scratchStart<=w2n a ->Yd7(w2n a)(globals en) ->Ywz en a.
End Q2z.

Module QmU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R.

Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Import QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qac QQx Q4y Qbh.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
reached prologue en site caller ->YN site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(Ydcb en caller site args msg(proj1 M)At Here
(YWs en ev msg E(Ycf en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(YdcW en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(Ydqm caller _ _ from(Ybd _ _ _ _ Msg)A)
|exact(Ydqm caller _ _ to(Ybd _ _ _ _ Msg)B)].
Qed.






Import Qew Q2z QZb Qcy QqR QdK Qxv QjH.
End QmU.

Module QbM1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKf QEh Qs5 Qa9 Qbk QaT QG Qaf QJ QQ QT QN Qao Qaz Qau Qaj QaI Qae QdF Qa8 QgZ Qb06 QbLd Qck QGU Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import QEh Qs5 Qca QxE Qa9 Qbk QeL QaT Qc8 Qah QG Qaf QJ QQ QT QN Qaz Qby QeE Qau Qaj QaI Qae QdG QmU QdF Qm5 QgZ Qa8 QcE QbLU QbIP QSg Qax7 QbIJ Qam Qtm QbI8 QbIK QaR QaC QaW QaQ Qax8 QaH QY Qiz QaA Qbs.
Definition Yfvr {F}(en:state 64 F):=exists bs pl rows n bo arr tx log builder msg fence first,
Ybu en bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log).
End QbM1.

Module QbM2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIK QbIJ QbI9 QbI2 QbI3 Qtm QbI8 QcR QmZ SiteEm Qa2 Qci QJ Qao Qaf QG QQ QT QN Qab Qmy QdZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QbIL QbIO Qax7 Qax8 Qck Qax Qam Qiz Qaa.

Import QbLU QbM1 QbIQ Qak QbHz Qm6 QdZ Qmy QaI QaA QaR QEh.
Definition Yfvs(p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with
|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&(w2n off=?24)
|_=>false end
|_=>false end.
Example destruction_mark_scope:
forallb(fun p=>negb(Yfvs p))(subs Ycs)=true/\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||
forallb(fun p=>negb(Yfvs p))(subs(bodyof g)))YON=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbM2.

Module QbM3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKf Qs5 Qca Qa9 Qbk QeL QaT Qc8 Qah QG Qaf QJ QQ QT QN Qaa Qao Qaz Qby QcY Qdx QbBl QbBm QaC QeE Qau Qaj QaI Qae.
Open Scope N_scope.
Local Opaque evaluate.

Import Qtm QEh.
Example delegation_requires_initialized_tables:
Ye7 Yd3 ProofBatch0087.Qs5.Y1b
ProofBatch0087.Qs5.Yfjf Ycs=false.
Proof. vm_compute;reflexivity. Qed.

Theorem Yfvt input ctxt s0 k en p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs en ->reached Ycs en p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\w2n(YE bs)+64<=w2n tx.
Proof.
intros D start Root Local Bs Ts Pos;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _ C Good delegation_requires_initialized_tables Root)as(q&st&Q&At&Path).
pose proof(Yc5 Yd3 _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Path Local)as Full.
destruct(YCd input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(log&Lo&Hi&_).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YP _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
rewrite(proj2(Yak _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End QbM3.

Module QbM4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QtS QdZ Qel Qbf Qab Q0d Qag Qbg QJ Qaf QN QT Qa2 Qci Qoo QMt QdI Qam Qeb Qsk Qaa QQ Qbc Qad QaD Qaw QbQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.

Import Qm6 QbKe Qas QoK QbHz Qao Q5k QaR QlS Qad Qmy QaI QaW Qbt QzI QbV Qoh QZ Qaq Qak QY QaH Qab QaQ QU Qae Qb1 Qbp Qbb QVL Qar QbG.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem Yfvu {F}(s u:state 64 F)q args buf bs tx msg fence first owns bytes b ls rt:
mapped s ->Y7 s bs tx msg fence first owns ->owns buf bytes ->52<=bytes ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n tx ->
lreach getcode s q u ->YN q(strlit "htab_set")args ->
QJ.entry_call u(strlit "htab_set")args b ls rt ->exists hp r,YK7(set_locals ls(dec_clock u))hp r.
Proof.
intros M Tables O Len Sk Gap At Here Enter.
destruct(Yfrf s u q args buf M Sk ltac:(pose proof(w2n_lt tx);lia)At Here)as(-> &K&G&D&B&Write).
destruct Here as(_& <-).
destruct Tables as(hp&os&fs&ws&H&Al&Cap&_&Room&_&_&_&_&Ts&_&Tx&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybl s tx _ _ spec Tx I)as(pre&target&post&Where& (Slot&_)).
assert(T:List.In target((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left).
destruct(proj1 Rows target T)as((Base&Width&Wide&Live) &Away).
assert(SlotU:Yan u tx 40(Yx target)).
{ destruct Slot as(Dom&Cell);split;[now rewrite D|]. unfold Yj;rewrite Write;[exact Cell|right;rewrite Yq by(pose proof(w2n_lt fence);lia);lia]. }
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
destruct(Ydh u _ _ b ls rt _ _ _ 0%nat(strlit "t")(YcPW(strlit "ts")40)
(proj1 Mu)Enter Yfj7 eq_refl eq_refl)as(tab&_&Rd&Tab).
rewrite(YcPX u(strlit "ts")tx 40 _ ltac:(rewrite G;exact Ts)SlotU)in Rd;injection Rd as<-.
exists hp,target;split;[exact Mu|split;[exact Tab|split;[change(Yo u hp);unfold Yo;now rewrite G|split;[exact Cap|]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly s _ hp hp _ _ _(table_lanes target)_ Live(N.le_refl _)Width eq_refl);[exact D|exact B|].
intros c n a Seg Cell;apply Write;specialize(Away buf bytes c n O Seg);unfold YB in Cell;unfold YU in Away;lia.
Qed.
End QbM4.

Module QbM5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKf Qs5 Qca Qa9 Qbk QeL QaT Qc8 Qah QG Qaf QJ QQ QT QN Qaa Qao Qaz Qby QcY Qdx QbBl QbBm QaC QeE Qau Qaj QaI Qae.
Open Scope N_scope.
Local Opaque evaluate.

Import Qtm QEh QbM3 QbKj QbM4 Qab Qmy Qak QaR QbI8 Qa2.
Definition Yfvv {F}(en:state 64 F):=forall u,reached Ycs en(Yh guestFn_get_code)u ->
exists bs tx msg fence first owns bytes,Y7 u bs tx msg fence first owns/\
owns(YE bs)bytes/\52<=bytes.

Theorem Yfvw input ctxt s0 k en site s key value b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs en ->Yfvv en ->reached Ycs en site s ->
YN site(strlit "htab_set")[Yba(strlit "ts")40;key;value] ->
QJ.entry_call s(strlit "htab_set")[Yba(strlit "ts")40;key;value]b ls rt ->
exists hp row,YK7(set_locals ls(dec_clock s))hp row.
Proof.
intros D start Root Rows At Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Mark:Yfrn site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(Yfro Yfrn en s site(proj1 delegated_code_check)(proj2 delegated_code_check)(proj1 Me)At Mark)
as(u&Prior&Path).
destruct(Rows u Prior)as(bs&tx&msg&fence&first&owns&len&Tables&O&Fit).
pose proof Tables as(hp&os&fs&ws&_&_&_&Pos&_&_&_&_&Bs&Ts&_).
destruct(Yfvt input ctxt s0 k en _ u bs tx D Root Prior Bs Ts Pos)as(Sk&End).
exact(Yfvu u s site _(YE bs)bs tx msg fence first owns len b ls rt(path_mapped _ _ _ _ Me Prior)
Tables O Fit Sk ltac:(lia)Path Here Enter).
Qed.
End QbM5.

Module QbM6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbLP QbJ3 QbLN QbIX QbIW QbLT QbIT QbI6 QbM2 Qak QbM1 QbLU QEh QbIM QbIQ QbIP QbIL QbI2 QbI3 Qtm QbI8 QJ Qao Qaf QG QaR QaC QQ QT QN Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QbM5.
Definition Yfvx {F}(en:state 64 F)(needs_row:exp 64->Prop):=
forall site s x key value b ls rt,reached Ycs en site s ->
YN site(strlit "htab_set")[x;key;value] ->
YfkP site=false ->YfjJ site=false ->YfjT site=false ->
QJ.entry_call s(strlit "htab_set")[x;key;value]b ls rt ->Yfkm site=false ->x<>Yba(strlit "ts")24 ->x<>Yba(strlit "ev")168 ->needs_row x ->Yfkh s(set_locals ls(dec_clock s))x.

Definition Yfvy {F}(en:state 64 F):=
(forall u,reached Ycs en(YKJ false)u ->
exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached Ycs en(Yh guestFn_destroy_storage)writer ->Yfvr writer) /\
Yfmt en/\YftU en/\
(Yfvx en(fun _=>True) \/
Yfvv en/\Yfvx en(fun x=>x<>Yba(strlit "ts")40)).

Import SourceSemantics Parameters.
Import Qjp Qau Qaj Qva QxK Qav.
End QbM6.

Module QbM7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbLP QbJ3 QbLN QbIX QbIW QbLT QbIT QbI6 QbM2 Qak QbM1 QbLU QEh QbIM QbIQ QbIP QbIL QbI2 QbI3 Qtm QbI8 QJ Qao Qaf QG QaR QaC QQ QT QN Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QbM5 QbKc QbM6 QbIN Qu1 Qad Qao Qa2 Qci Qm6 QdZ.

Definition Yfvz {F}(en:state 64 F):=forall g u,In g YfrW ->reached Ycs en(bodyof g)u ->
exists bs tx msg fence first owns,Y7 u bs tx msg fence first owns.

Theorem Yfw0 {F}(en:state 64 F):
code en=Yi ->Yfvz en ->Yfvx en(fun x=>x<>Yba(strlit "ts")40).
Proof.
intros C Rows site s x key val b ls rt V Here Fw S R Enter Pair NotStorage NotWarm NotCode.
destruct(YfkZ en s site _ C V Here Fw S R)as(y&k&v& [= <- <- <-] &Cases).
assert(Handles:x=Yba(strlit "bs")72 \/x=Yba(strlit "ts")8).
{ destruct Cases as[->|[->|[A|[A|[A|[A|A]]]]]];try tauto;
destruct site;try contradiction;destruct Here as[-> ->];discriminate Pair. }
assert(Mark:account_mark site=true)by(destruct Handles as[->| ->];destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(YfrZ en s site C V Mark)as(g&Member&At).
destruct(Rows g s Member At)as(bs&tx&msg&fence&first&owns&Tables).
pose proof Tables as(hp&os&fs&ws&H&A&Cap&_).
assert(T:Y7(set_locals ls(dec_clock s))bs tx msg fence first owns).
{ apply(YFz s(set_locals ls(dec_clock s))bs tx msg fence first hp hp owns Tables H H A ltac:(lia));reflexivity. }
destruct Handles as[->| ->];exists bs,tx,msg,fence,first,owns;split;[exact T|discriminate|exact T|discriminate].
Qed.
End QbM7.

Module QbM8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbk QbI2 Q9x QbKc QbKZ Qtm Q1P QaT Qax Qaf QJ QN QT Qci Qa2.

Import QbKd QbJ3 QbJ0.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>Yfmu a|_=>false end.
Example warm_gate_checks:
forallb(cut_entry Yfra warm_body_mark Yfrc)(functions guestAst)=true/\
Ye7 Yfra warm_body_mark Yfrc Ycs=true/\
Ye7 Yfra warm_body_mark Yfrc(Yh guestFn_warm_address)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yfw1 {F}(en e:state 64 F):
code en=Yi ->reached Ycs en(Yh guestFn_warm_address)e ->
exists gate,lreach Ycs en Yjq gate/\reached Yjq gate(Yh guestFn_warm_address)e.
Proof.
intros C At;destruct warm_gate_checks as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad At)as(q&gate&On&Pre&Post).
destruct reader_gate_checks as(_&_&_&_&Lex&Unique).
pose proof(YfjL Yfra en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter Yfra(subs Ycs)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]).
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End QbM8.

Module QbM9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbKd QbLR QbLO QbKb QMo QbM7 QbM5 Q9x Qtm QbKc QbKZ QbLQ QaA QgG Qar QaR QG Qaf QJ Qa2 Qci QT QN QU QdZ Qaz Qao.
Open Scope N_scope.

Import QcR Qae QaL QY QbM8 QbJ3 Qks Qb9 QbIP Qax6 QaA Qas QlS QbG Qbb QaH Qbt Qjd Qaq Qad QbA QBw QF1 QeH QaI QaF QaQ Qao Qaa QQ Qdc.

Lemma Yfw2 {F}(e:state 64 F)bs tx msg fence first owns child:
Y7 e bs tx msg fence first owns ->Ydc e child msg ->
exists hp row,Yo e hp/\w2n hp<=w2n Yz/\YF e child/\Yj e child 168=Word(Yx row) /\
Ybe e hp row/\Yav owns row.
Proof.
intros Cat(tab&Ev&Slot&Cell).
pose proof Cat as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybl _ _ _ _ _ Warm ltac:(left;reflexivity))as(pre&item&post&Eq& ((Dom&Field) &_)).
change(Yj e msg 152=Word(Yx item))in Field;rewrite Cell in Field;injection Field as Id.
assert(Member:YeLq e bs tx msg tab).
{ exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(conj Dom Cell)]]. }
destruct(Yfke e bs tx msg fence first owns tab Cat Member)as(hp&row&H&Max& <- &Ready&Apart).
exists hp,row;auto 8.
Qed.
End QbM9.

Module QQL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QBw QHu Qdc Qas QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QY QQ QJ QQm Qcp QbQ QaU Qnk QZz Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QQm Q1O Qoh Qcp Qas Qaq Qm6 QaB Qhw QY QU QZ Qly QiH QjI QeP QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import words.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE.
Import asm.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT QlI Qax Qbv QIz QN Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN QEE Qac Qcl Qbs QaR Qb9 QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QjI QFX QK4 QFp QHU QpK.


Import QMz QOc.

Import QOW QLH QJO QIE QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ Qxw QazN QOX Qas Qad Qd5 Qw2 QzD QrX QkU QaC.

Import QcW Qaq QaI Qfi QlS Qbp Qbj Qbt QaH QbG QaA QY QZ QiE QeP Qcp QiH Qb8 Qbz Qap.
Import ffi.
Import QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qaz Qcc QeQ Qan Qb1 Qar Qe9 Qh5 Qmt Qic Qkp Qes Qcl Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qaa Qaf QbR Qje QdV QmQ Qd7 QT Qcr QaC QgO QQ Qab Qgr Qac QiX QN.

Import Qj5 QCE QPU Qhv QyQ QlS QbG.



Import Qn6 Qb78 Qb77 Qay6 QeH QBf Qdf QaQ QbQ QaW Qbb Qbt Qad QaO Qaq QaH Qec QY QU Qae Qzz QnQ QCX Q8l Qty Qez QkI Qem Qbs QGO Qd5 QRc Qd2 Qak QZ QbA QfH Qb3I.
Import QbIb QbIZ QbKB Q6y Q0L QbIa QBw QbIY QF1 Qao Qa2 QOj Qve QaU Qa3 Qqr Qlt Qit Qbu Qb2 Qb8L QG Qah ProtectedGlobal Qbv Qam Qih Qjd Q3h QcN QJ Qa5 Qaw QbKA.
Import QV4 QLv QcF Qbd Qb9 Qbj QSj.

Import Qdc Qas Qfi QaI QcW QbKX QbKW QbKD Q6o QaR QaA QMo Qcp Qjz QnK Qcj QbKb QbM9 Qks.
Open Scope N_scope.

Lemma YlE {F}(s:state 64 F)(a b:word 64):Yo s a ->Yo s b ->a=b.
Proof. unfold Yo;intros A B;rewrite A in B;injection B as E;exact E. Qed.





 
End QQL.

Module QbMA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QBw QHu Qdc Qas QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QY QQ QJ QQm Qcp QbQ QaU Qnk QZz Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QQm Q1O Qoh Qcp Qas Qaq Qm6 QaB Qhw QY QU QZ Qly QiH QjI QeP QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import words.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE.
Import asm.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT QlI Qax Qbv QIz QN Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN QEE Qac Qcl Qbs QaR Qb9 QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QjI QFX QK4 QFp QHU QpK.


Import QMz QOc.

Import QOW QLH QJO QIE QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ Qxw QazN QOX Qas Qad Qd5 Qw2 QzD QrX QkU QaC.

Import QcW Qaq QaI Qfi QlS Qbp Qbj Qbt QaH QbG QaA QY QZ QiE QeP Qcp QiH Qb8 Qbz Qap.
Import ffi.
Import QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qaz Qcc QeQ Qan Qb1 Qar Qe9 Qh5 Qmt Qic Qes Qcl Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qaf QbR Qje QmQ Qd7 QaA Qcr QaC QgO Qab Qgr QiX.

Import Qj5 QCE QPU QlS QbG.



Import Qn6 Qb78 Qb77 Qay6 QeH QBf QaI QaR QaW Qbb Qbt Qfi Qec QCX Q8l Qty Qez QkI Qem Qbs QGO Qd5 QRc Qd2 QbA Qjz.
Import QbIb QbIZ QbKB Q6y Q0L QbIa QBw QbIY QF1 Qao Qa2 QOj Qve QaU Qa3 Qqr Qlt Qit Qbu Qb2 Qb8L QG ProtectedGlobal Qbv Qam Qih Qjd Q3h QcN Qa5.
Import QbKW QV4 QcF Qbd Qb9 QSj.

Import Qdc Qas QN QT QU QaZ QaK Qll Qa6 QjK Qsx QLF Qaw QQ Qad Qae Qbc Qo0 Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QJ Qbo Qac QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QVq.

Import QarK Quz Qlb QXo Qaa Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ QarQ Q6u.

Import QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk Qat9 Qkp QatV Qatm Qatn QdI Qag Qww Qdf Qhv QyQ Qb59 QLv QfH Qb3I QbKX QdV QbKA Qcj Qbj.
Open Scope N_scope.

 
Definition band_region(X:word 64->N->Prop)(lo:N)(hp:word 64)(b:word 64)(n:N):Prop:=
lo<=w2n b/\w2n b+n<=w2n hp/\(X b n \/(n=8/\exists p k,X p k/\YB p k b)).

Lemma Yfw3 X lo hp b n:band_region X lo hp b n ->24<=n ->X b n.
Proof. intros(_&_& [Xb|(-> &_)])W;[exact Xb|lia]. Qed.

 
Lemma Yfw4 {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X lo hp:
YwN t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(band_region X lo hp) ->
YwN t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(Yfw3 X lo hp b len(DirCover b len P)).
exact(proj1(proj2(Ync t h0 dir parts records zones Dir b len P))).
Qed.

 
Lemma Yfw5 {F}(t:state 64 F)bs tx msg owns X lo hp:
Yjr t bs tx msg owns(band_region X lo hp) ->Yjr t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& (_&_& [Xb|(-> &p&k&Xp&Cp)]) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YB in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.

 
Lemma Yfw6 {F}(t:state 64 F)top X lo hp:
Y5B t top(band_region X lo hp) ->Y5B t top X.
Proof.
intros C ix N R b len S;apply(Yfw3 X lo hp b len(C ix N R b len S)).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcA t top _ _ _ _ Ri Bi Si b len S))).
Qed.
End QbMA.

Module QNG.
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
Import QaH Qae QdM Qah QAy Qb6z Qb70 Qb72 Qb73 Qb71 Qjz QBf Qpq QrJ Qpv Qem Qb74 Qbz Qaxi QbR QeG QdA.
Lemma YtS {F}(s:state 64 F)hp r b n:
Ybe s hp r ->YZ r b n ->w2n(Yx r)<=w2n b.
Proof.
intros(_&_&_&_&_&_&_&_&pos&z&live&slots&Lay&_)Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Yfw7 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp ix rv:
let owns:=Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->
(forall b n,YZ ix b n ->w2n dir<=w2n b/\ w2n b+n<=w2n buf) ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->
w2n buf<=w2n(Yaa(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx ix)) /\ YaB t top ix/\
forall b n a,YZ ix b n ->YB b n a ->memory t a=memory s a.
Proof.
intros owns M Sk(Runtime&h&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Rest)P Named Ready Span Early Dbuf Btx ReadFloor Run.
unfold Yo in H,P;rewrite P in H;injection H as<-.
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&_&_&_&_&Ts&_).
unfold Yo in Ptr;rewrite P in Ptr;injection Ptr as<-.
set(spec:=Build_record_table 40 52 56 8).
destruct(Ybl s tx _ _ spec T ltac:(unfold spec;cbn;tauto))as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YZ q p size ->YU(YE bs)52 p size).
{ intros p size S;pose proof(Apart _ 64 p size ltac:(apply QgG.active_key_region)S);unfold YU in*;lia. }
destruct(Yezm s t hp tx _ q rv M P A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as((top&Hp&Al&Grow) &_&Keep).
assert(Addr:Yaa(memory s)tx 40=Yx q).
{ unfold Yaa;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(Yx q))in V;now rewrite V. }
rewrite Addr in ReadFloor.
assert(Words:forall b n a,YZ ix b n ->YB b n a ->memory t a=memory s a).
{ intros b n a S C;destruct Ready as(Base&Width&Wide&Live).
destruct(Yha _ _ _ _ _ _ Live Base Wide b n S)as(Lo&Size&End).
destruct(Span b n S)as(Left&Right);apply(Keep b n a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(YtS s hp q c k Row Src);left;lia. }
exists top;split;[exact Hp|split;[exact Al|split;[exact Grow|split;[|split;[|exact Words]]]]].
- rewrite(Yap _ _(proj1 storage_index_global_closed)(body,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- destruct Ready as(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(YfF s t hp top _ _ _(table_lanes ix)_ Live(proj1 Grow)Width eq_refl(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words).
Qed.
End QNG.

Module QbMB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QBw QHu Qdc Qas QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QY QQ QJ QQm Qcp QbQ QaU Qnk QZz Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QQm Q1O Qoh Qcp Qas Qaq Qm6 QaB Qhw QY QU QZ Qly QiH QjI QeP QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import words.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE.
Import asm.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT QlI Qax Qbv QIz QN Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN QEE Qac Qcl Qbs QaR Qb9 QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QjI QFX QK4 QFp QHU QpK.


Import QMz QOc.

Import QOW QLH QJO QIE QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ Qxw QazN QOX Qas Qad Qd5 Qw2 QzD QrX QkU QaC.

Import QcW Qaq QaI Qfi QlS Qbp Qbj Qbt QaH QbG QaA QY QZ QiE QeP Qcp QiH Qb8 Qbz Qap.
Import ffi.
Import QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qaz Qcc QeQ Qan Qb1 Qar Qe9 Qh5 Qmt Qic Qes Qcl Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qaf QbR Qje QmQ QaA Qcr QaC QgO Qab Qgr QiX.

Import Qj5 QCE QPU QlS QbG.



Import Qn6 Qb78 Qb77 Qay6 QeH QBf QaI QaR QaW Qbb Qbt Qfi Qec QCX Q8l Qty Qez QkI Qem Qbs QGO Qd5 QRc Qd2 QbA Qjz.
Import QbIb QbIZ QbKB Q6y Q0L QbIa QBw QbIY QF1 Qao Qa2 QOj Qve QaU Qa3 Qqr Qlt Qit Qbu Qb2 Qb8L QG ProtectedGlobal Qbv Qam Qih Qjd Q3h QcN Qa5.
Import QbKW QV4 QcF Qbd QSj.

Import Qdc Qas QN QT QU QaZ QaK Qll Qa6 QjK Qsx QLF Qaw QQ Qad Qae Qbc Qo0 Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QJ Qbo Qac QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QVq.

Import QarK Quz Qlb QXo Qaa Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ QarQ Q6u.

Import QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk Qat9 Qkp QatV Qatm Qatn QdI Qag Qww Qdf Qhv QyQ Qb59 QLv QfH Qb3I QdV QbKA Qcj Qbj QbMA QbKX QQL Qd7 QNG Qb9.
Open Scope N_scope.

 
Theorem Yfw8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top:word 64)(owns X:word 64->N->Prop)(lo:N):
mapped s ->YwN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Yby s msg ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
Yjr s bs tx msg owns X ->Y5B s hp X ->
(forall old fresh warm,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->
YcY s hp owns((old++fresh)++warm) ->
forall a,Yh9 bs tx msg((old++fresh)++warm)a ->lo<=w2n a/\w2n a+8<=w2n hp) ->
lo<=floor ->
lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YwN t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\Yby t msg/\
Yjr t bs tx msg owns X/\Y5B t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->
YaB s hp ix ->forall b len,YZ ix b len ->lo<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(YlE s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Ya7 s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(YtS s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=band_region X lo hp).
assert(RCY:YwN s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(YlE s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;split;[pose proof(YuU s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P);lia|split;[|left;exact(DirCover b len P)]].
exact(proj2(proj2(Ync s hp dir parts records zones Dir b len P))). }
assert(CovY:Yjr s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(YlE s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(La&Ha).
exists a,8;split;[split;[exact La|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|].
unfold YB;lia. }
assert(IxY:Y5B s hp Y).
{ intros ix Nm R b len S;split;[exact(IxL ix Nm R b len S)|split;[|left;exact(IxCov ix Nm R b len S)]].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcA s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YB b len a ->memory t a=memory s a).
{ intros b len a(Lb&Hb&_)Ca;unfold YB in Ca;apply Band;lia. }
destruct(YfqO s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y
M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(Yfw4 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X lo hp RCt)|split;[exact Ixt|split]].
- exact(Yfw5 t bs tx msg owns X lo hp Covt).
- exact(Yfw6 t top X lo hp IxCt).
Qed.
End QbMB.

Module Q9y.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QBw QHu Qdc Qas QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QY QQ QJ QQm Qcp QbQ QaU Qnk QZz Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QQm Q1O Qoh Qcp Qas Qaq Qm6 QaB Qhw QY QU QZ Qly QiH QjI QeP QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import words.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE.
Import asm.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT QlI Qax Qbv QIz QN Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN QEE Qac Qcl Qbs QaR Qb9 QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QjI QFX QK4 QFp QHU QpK.


Import QMz QOc.

Import QOW QLH QJO QIE QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ Qxw QazN QOX Qas Qad Qd5 Qw2 QzD QrX QkU QaC.

Import QcW Qaq QaI Qfi QlS Qbp Qbj Qbt QaH QbG QaA QY QZ QiE QeP Qcp QiH Qb8 Qbz Qap.
Import ffi.
Import QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qcc QeQ Qan Qb1 Qar Qe9 Qh5 Qmt Qic Qes Qcl Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qaf QbR Qje QmQ Qcr QaC QgO Qab Qgr QiX.

Import Qj5 QCE QPU QlS QbG.



Import Qn6 Qb78 Qb77 Qay6 QeH QBf Qfi Qec QCX Q8l Qty Qez QkI Qem Qbs QGO QRc Qd2 QbA Qjz.
Import QbIb QbIZ QbKB Q6y Q0L QbIa QBw QbIY QF1 Qao Qa2 QOj Qve QaU Qa3 Qqr Qlt Qit Qbu Qb2 Qb8L QG ProtectedGlobal Qbv Qam Qih Qjd Q3h QcN.
Import QbKW QV4 Qb9 QSj.


Import QN QT QU QaZ QaK Qll Qa6 QjK Qsx QLF Qaw QQ Qo0 Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QJ Qbo Qac QgS QbQ QcC QaH Qgv QZ QUq Qdu QT2 QVq.

Import QarK Quz Qlb QXo Qaa Qzz QR6 QRL QA2 Q1d Qn9 Q5H QarP QnQ QarQ Q6u.

Import QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk Qat9 Qkp QatV Qatm Qatn QdI Qag Qww Qdf Qhv QyQ Qb59 QLv QfH Qb3I QdV QbKA Qcj QbMA QbKX Qd7 QgG Qaz Qbc QkZ QaA Qbd QcF Qbb Qaq Qas QaI QaQ Qad Qa5 Qdc Qbt QaW Qae QbMB QqP Qd5 Qbj QQL QaR.
Open Scope N_scope.

 
Lemma YWh {F}(s:state 64 F)(bs tx msg fence first hp:word 64)owns old fresh warm:
Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s hp ->
YcY s hp owns((old++fresh)++warm) ->
forall a,Yh9 bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros RT Pre H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(YlE s h hp Ptr H)as E;subst h.
unfold Yh9 in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YB in C;try lia.
destruct(proj1 G r I)as(R&Ap).
pose proof(Yet3 s hp r bs b len R Seg(Ap _ _ b len Pre Seg))as Lb.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcA s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
lia.
Qed.
End Q9y.

Module QbMC.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QY6 QlH QqE Qwe Qa9c QuC.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QBw QHu Qdc Qas QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QY QQ QJ QQm Qcp QbQ QaU Qnk QZz Qax QN QT.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QQm Q1O Qoh Qcp Qas Qaq Qm6 QaB Qhw QY QU QZ Qly QiH QjI QeP QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE.
Import asm.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import Qao QAE Qa1 QiZ QdI QbD QjV Qel QtB QdZ QlH.

Import Qpc QfE Qex QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ QGW QGa QAT QlI Qbv QIz Qa8 Qby QJI QBM QFG QKp QFg QBn QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QgD.
Import QNp QIV QMO Qa2 QHy QKh QJ2 QKz QIN QEE.


Import QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QaB QC6 QMK QzW QHk Qyw QMX QGp QOi QjI QFX QK4 QHU.


Import QMz QOc.

Import QOW QLH QJO QIE QHZ QNN QPf QOx QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP Qkk QP0 QPm QO7 QO2 QtN Qd2 Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ Qxw QazN QOX Qw2 QzD QrX QkU QaC.

Import QcW.

Import Qbp.

Import QiH Qb8 Qbz Qap QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qaz Qcc QeQ Qan Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qmt Qic Qem Qkp Qes Qcl Qnl QkX QeR Qyk QaQ Qkk QB1 QlP QNM Qaa Qaf QaH QaO QbQ QbR Qje QdV Qdf QmQ Qd7 QaA QY QT QU Qcr QZ QaC QgO QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qn6 QkI Qj5 QCE QPU Qhv QyQ QeH Qty QRc Qd5 QlS QbG QGO.

Import QLv Qjz Qo2 Qwe QqE QaU.
Open Scope N_scope.

Example warm_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)(Yh guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfw9 {F}:@YDu F(Yh guestFn_warm_address).
Proof. exact(Yke _(YjP 11)_ warm_cannot_raise_evm). Qed.
 
Lemma YfwA {F}(s t:state 64 F)o:code s=Yi ->
evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yaf o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros C E Fin;destruct o as[res|];cbn in Fin;[|contradiction].
destruct res;cbn in Fin;try contradiction.
all:lazymatch goal with
|E:evaluate(_,_)=(Some(panSem.Return ?w),_)|-_=>exists w;reflexivity
|E:evaluate(_,_)=(Some(Exception ?g ?x),_)|-_=>subst g;destruct(Yfw9 s t x C E)
end.
Qed.
End QbMC.

Module QbMD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QBw QHu Qdc Qas QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QY QQ QJ QQm Qcp QbQ QaU Qnk QZz Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QQm Q1O Qoh Qcp Qas Qaq Qm6 QaB Qhw QY QU QZ Qly QiH QjI QeP QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import words.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE.
Import asm.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT QlI Qax Qbv QIz QN Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN QEE Qac Qcl Qbs QaR Qb9 QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QjI QFX QK4 QFp QHU QpK.


Import QMz QOc.

Import QOW QLH QJO QIE QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ Qxw QazN QOX Qas Qad Qd5 Qw2 QzD QrX QkU QaC.

Import QcW Qaq QaI Qfi QlS Qbp Qbj Qbt QaH QbG QaA QY QZ QiE QeP Qcp QiH Qb8 Qbz Qap.
Import ffi.
Import QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qaz Qcc QeQ Qan Qar Qe9 Qh5 Qmt Qic Qkp Qes Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qaa Qaf QbR Qje QdV QmQ Qd7 Qcr QaC QgO Qab Qgr Qac QiX.

Import Qj5 QCE QPU Qhv QyQ QlS QbG.



Import Qn6 Qb78 Qb77 Qay6 QeH QBf Qdf QaQ QbQ QaW Qbb Qad QaO QaH Qec Qae Qzz QnQ QCX Q8l Qty Qez QkI Qem QGO Qd5 QRc Qd2 QbA QfH Qb3I.
Import QbIb QbIZ QbKB Q6y Q0L QbIa QBw QbIY QF1 Qa2 QOj Qve Qa3 Qqr Qlt Qit Qbu Qb8L QG Qah ProtectedGlobal Qbv Qam Qih Qjd Q3h QcN QJ QbKA.
Import QV4 QLv Qbd Qb9 Qbj QSj.

Import Qdc Qas Qfi QcW QbKX QbKD QaR QMo Qcp Qjz QnK Qcj.

Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY Qim Qav Qhq Qig QaP QfU Qwf Qxq QbMC Q6o QXD QZ QbKb QbM9 Qks QaU QPZ QaA Qa5 QfL QhZ Qb2 Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq QcB Qcw Qj0 QgK QFb Qsm QiL QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QhE Qap QQL QbKW QaI Qb8 QiE Qbz.
Open Scope N_scope.

Lemma YfwB {F}(s:state 64 F)(msg:word 64)wl:
List.Forall2(YaR s msg)QaA.message_access_rows wl ->
exists w1,List.In w1 wl/\Yj s msg 152=Word(Yx w1) /\Yau w1=20.
Proof.
intros W;unfold QaA.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|split;[exact(proj2(proj1 R1))|exact(proj1(proj2 R1))]].
Qed.

 
Lemma YfwC {F}(s t:state 64 F)(child:word 64)ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists tab,Yj s child 168=Word tab.
Proof.
intros M Ev Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaD _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydh s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab&_&Etab&_).
exists tab;exact(YeeH s _ child 168 tab Ev Etab).
Qed.

 
Lemma YfwD {F}(s t:state 64 F)(child:word 64)ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yuh s bs pl rows n bo arr tx log builder msg fence first child ->
exists r,Yj s msg 152=Word(Yx r) /\Yj s child 168=Word(Yx r) /\Yau r<=24/\
forall hp,Yo s hp ->YaP s hp r.
Proof.
intros M Ev Run(RM& (L168&_) &W152&_).
destruct(YfwC s t child ret M Ev Run)as(tab&Wt).
destruct W152 as(h1&r&G152&Tr1).
assert(Et:tab=Yx r).
{ unfold Yaa in L168;unfold Yj in Wt,G152;rewrite Wt,G152 in L168;exact L168. }
subst tab.
destruct RM as(h0&old&fresh&warm&H0&_&_&_&_&_&_&_&_&_&_&_&Wl&G&_&_).
destruct(YfwB s msg warm Wl)as(w1&Iw&Ew1&Bw).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:Yx w1=Yx r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(Ya7 s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|split;[exact Wt|split]].
- rewrite Bw;lia.
- intros hp H;pose proof(YlE s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
End QbMD.

Module QbME.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QBw QHu Qdc Qas QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QY QQ QJ QQm Qcp QbQ QaU Qnk QZz Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QQm Q1O Qoh Qcp Qas Qaq Qm6 QaB Qhw QY QU QZ Qly QiH QjI QeP QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import words.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE.
Import asm.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT QlI Qax Qbv QIz QN Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN QEE Qac Qcl Qbs QaR Qb9 QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QjI QFX QK4 QFp QHU QpK.


Import QMz QOc.

Import QOW QLH QJO QIE QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ Qxw QazN QOX Qas Qad Qd5 Qw2 QzD QrX QkU QaC.

Import QcW Qaq QaI Qfi QlS Qbp Qbj Qbt QaH QbG QaA QY QZ QiE QeP Qcp QiH Qb8 Qbz Qap.
Import ffi.
Import QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qaz Qcc QeQ Qan Qar Qe9 Qh5 Qmt Qic Qkp Qes Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qaa Qaf QbR Qje QdV QmQ Qd7 Qcr QaC QgO Qab Qgr Qac QiX.

Import Qj5 QCE QPU Qhv QyQ QlS QbG.



Import Qn6 Qb78 Qb77 Qay6 QeH QBf Qdf QaQ QbQ QaW Qbb Qad QaO QaH Qec Qae Qzz QnQ QCX Q8l Qty Qez QkI Qem QGO Qd5 QRc Qd2 QbA QfH Qb3I.
Import QbIb QbIZ QbKB Q6y Q0L QbIa QBw QbIY QF1 Qa2 QOj Qve Qa3 Qqr Qlt Qit Qbu Qb8L QG Qah ProtectedGlobal Qbv Qam Qih Qjd Q3h QcN QJ QbKA.
Import QV4 QLv Qbd Qb9 Qbj QSj.

Import Qdc Qas Qfi QcW QbKX QbKD QaR QMo Qcp Qjz QnK Qcj.

Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY Qim Qav Qhq Qig QaP QfU Qwf Qxq Q6o QXD QZ QbKb QbM9 Qks QaU QPZ QaA Qa5 QfL QhZ Qb2 Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq QcB Qcw Qj0 QgK QFb Qsm QiL QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QhE Qap QQL QbKW QaI Qb8 QiE Qbz QbMD QbMC.
Open Scope N_scope.

 
Lemma YfwE {F}(s t:state 64 F)ret:
mapped s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,Ya s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaD _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydh s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw&_&Ek&_).
exists kw;cbn[eval lookup_kvar]in Ek;unfold Ya;exact Ek.
Qed.

 
End QbME.

Module QbMF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qad Qae Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.
Import extra.
Import Qay QbI3 QbI5 QBw Q9x QcH QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5 QbIS QbIT QbIU Q8S QbIV QcD QgI QdP QhT Qag Qac Qbq Qbh QbJ Qbu QbIW Qqv Qrq QCk Qah Qce Qdz QZ QbU Q0D QpP QbIX QHu Qcp QQm QY Qdc Q88 QbIv QbIw QbIx QbJ3 QdJ QbJY QbJb QbJ5 QbJP QbJQ QbJR QbJS QbJU QaU QNf Qan Qj2 QfO Ql3 Qql Qdx Qft QaS Qyq Q1B QbJW.
Import words.
Import lemmas.
Import asm.
Import Parameters.
Import QG QJ Qax Qbl Qaf QN QT Qae Qaw Qay QU Qab Qdy Qfo Qam QbJ QBT Qa1 Qbx Qb11.
Import alignment.
Import QahE QaY QayJ Qb17 QSr QE4 QbE Qck QaT QzZ QcS QFl QaKg QayG Qb1A QFq Qb1C Qb1D Ql4 Qb1E Qb1F Qb18 Qb19 QbJZ QbJa Qb1G QFO QFw Qb1B QdJ Qjp QdT QayF QBT Qyq Qm6 Qo2 Qkw Qwe QNf QN QT QJ Qaf Qao Qaa Qae QbX Qab QvB QbE7 QaCv Qa2 Quu Qam QbED QXB QbEE Qad QZ Qci QU QY QC0 QDz Qhw Qel Qm3 QA8 QQ QjV Qap QEI Qay8 QbEH QbE0 QaP QaK QbN QgC QdZ Qaw QcU QcH Qdx Qeq QcG QcY QaS Qalc Qax Qbl Q1B QjX Qql QG QcT Qan Qaj Qj2 Qcb Ql3 QfO QdP QhT QpP Qag QaU Qbq QbJN QbJO QbJ4 QbJ5 QAm Qbu QbJc QbJb QbJP QbJQ.
Open Scope N_scope.

 
Theorem YfwF {F}(start en:state 64 F)cell ws:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YkQ en ->
YaJ(w2n cell+8)(globals en) ->w2n YG<=w2n cell ->w2n ws+640<=w2n cell ->
(forall p z,reached YkQ en p z ->FLOOKUP(globals z)Yhq=Some(ValWord ws)) ->
forall out t,evaluate(YkQ,en)=(out,t) ->YaW out ->memory t cell=memory en cell.
Proof.
intros M Base Full Floor Low WsLe Keep out t Run Good.
pose proof(YP _ _(proj1 M)_ _ Full)as C.
eapply(YfoC start en cell M Base Full Floor Low).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+exact(YfoE en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
*exact(YfoG en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
*destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(YfoI en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++exact(YfoK en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++assert(Id:f=strlit "secp256k1_recover").
{ unfold YfoB in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;exact(YfoZ start en pre fin q args body loc ret rr cell ws M Full Floor WsLe Keep Lex Call Entry Eval Flow).
- exact Run.
- exact Good.
Qed.
End QbMF.

Module QbMG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaI QaA Qb8 Qbz Qaq QaR Qas QaW QaQ QY Qa5 Qbj Qcl Qbs QbG.
Open Scope N_scope.
Theorem YfwG {F}(s:state 64 F)bs tx msg fence first owns child:
Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Ybg s child msg ->
forall off,off=168 \/off=176 ->w2n bs+80<=w2n(Yaa(memory s)child off).
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bs&Tx&Fence&Msg&Top&Bg&Tg&Block&Tr&Warm&Group&Unique&Bounds)Low(Ac&St).
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
lazymatch type of Group with YcY _ _ _ ?all=>assert(Bound:forall r,List.In r all ->w2n bs+80<=w2n(Yx r))end.
{ intros r Mem;destruct(proj1 Group r Mem)as((Base&_) &Apart).
specialize(Apart _ _ _ _ Low(or_introl(conj eq_refl eq_refl))).
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;assert(88<=sourceBase)by(vm_compute;discriminate);lia. }
intros off[->| ->];[rewrite Ac|rewrite St];unfold Yaa;unfold Yj in Sa,Sb;[rewrite Sa|rewrite Sb];cbn[theWord];
apply Bound;apply in_or_app;right;cbn;auto.
Qed.
Corollary YfwH {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:
Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybg s child msg ->
forall off,off=168 \/off=176 ->w2n bs+80<=w2n(Yaa(memory s)child off).
Proof.
intros Tables Links;apply(YfwG s bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)child Tables);[|exact Links].
left;left;right;right;right;right;right;split;reflexivity.
Qed.
End QbMG.

Module QbMH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXx Qbh QZ QaF Qac Qaa Qae QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam Q91 QNR QnK QeH QfH QaR Qh4 QfP Qaq Qf8 QAN Qrq QUx Qb3B QcR QdW Qb0F Qjd QbR Qg7 Qa3 Qad QbA Qbb QI3 QI9 QtT Qb3C Qb3D Qb3E Qb3G Qbc QiD QbG.
Import Base.
Import words.
Import Qhu QaP QaN Qab QbEI.
Import QmP Qao Qah ProtectedGlobal Qbv Qbr Qbg QcD QG Qae Qaw Qyg Qdy QU QjP Qac QQ Qaj Qaf.
Import QN QT Qam Qa3 Qfo QaeU Qbo QaB Qad QZ Qaa QJ QbJ.
Import alignment.
Import QGY Q1B.
Open Scope N_scope.

Example recovery_names_checked:
forallb(fun key=>call_global_check key(preserves_key key 8)YkQ)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YfwI {F}(e t:state 64 F)o:
code e=Yi ->evaluate(YkQ,e)=(o,t) ->
forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)recovery_names_checked key I)as Check;cbv beta in Check.
exact(YbG key _(Ybx key 8)YkQ Check e t o C Run).
Qed.

Import QcF Qbd Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl QCb Qbb Qb1.

Import QcW Qaq QaI Qfi QlS Qbp Qbj Qbt QaH QbG QaA QY QZ QiE QeP Qcp QiH Qb8 Qbz Qap.
Import panSem.
Import QBw QHu Qdc Qas QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QY QQ QJ QQm Qcp QbQ QaU Qnk QZz Qax QN QT.
Import extra.
Import QN QT Qae QQ Qag Qac QJ QQm Q1O Qoh Qas Qm6 QaB Qhw QY QU Qly QiH QeP Qbs Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE.
Import asm.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import list.
Import alist.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT Qb8 Qbz Qap QlI Qax Qbv QIz QN Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN QEE Qac QaA QbG Qcl Qbs QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt.

Import QOW QLH QJO QIE QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ QaI Qxw QazN QOX Qaq Qas Qad Qd5 Qbj Qw2 QzD QrX QkU QaC.
Import ffi.
Import QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qcc QeQ Qan Qb1 Qar Qe9 Qh5 Qmt Qic Qes Qcl Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qaf QbR Qje QmQ Qcr QaC QgO Qab Qgr QiX.

Import Qj5 QCE QPU QlS QbG.



Import Qn6 Qb78 Qb77 Qay6 QeH QBf Qec QCX Q8l Qty Qez QkI Qem Qbs QGO Qd2 QbA Qjz.
Import QbIb QbIZ QbKB Q6y Q0L QbIa QBw QbIY QF1 Qao Qa2 QOj Qve QaU Qa3 Qqr Qlt Qit Qbu Qb2 Qb8L QG ProtectedGlobal Qbv Qam Qih Qjd Q3h QcN.
Import QbKW QV4 QSj.


Import QN QT QU QaZ QaK Qll Qa6 QjK Qsx QLF Qaw QQ Qo0 Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QJ Qbo Qac QgS QbQ QcC QaH Qgv QZ QUq Qdu QT2 QVq.

Import QarK Quz Qlb QXo Qaa Qzz QR6 QRL QA2 Q1d Qn9 Q5H QarP QnQ QarQ Q6u.

Import QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk Qat9 Qkp QatV Qatm Qatn QdI Qag Qww Qdf Qhv QyQ Qb59 QLv QfH Qb3I QdV QbKA Qcj QbMA QbKX Qd7 QgG Qaz Qbc QkZ QaA Qbd QcF Qbb Qaq Qas QaI Qad Qa5 Qdc Qbt QaW Qae QbMB Qd5 Qbj QaR Qb9 QaQ Qfi QXD Q9y QRc QqP QiE Qcp QQL.

 
Lemma YfwJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(hp stop:word 64):
Yam s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros RM H Ht A Sp Gb Gt D B Band.
change(Y7 s bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first))in RM.
change(Y7 t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)).
destruct(Yzg s bs tx msg fence first hp _ RM H)as(old&fresh&warm&Bl&Tl&Wl&G&Fr).
apply(Fr t stop Ht A Sp Gb Gt D B).
intros a C;destruct(YWh s bs tx msg fence first hp _ old fresh warm RM
(Yka bs pl rows n bo arr tx log builder fence first)H G a C)as(Lo&Hi).
exact(Band a Lo Hi).
Qed.

 
Lemma YfwK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yam s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->
YbT s msg 152 ->YbT s msg 160 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YbT t msg 152/\YbT t msg 160.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&W&G&Unique&Bounds)Ptr L1 L2 Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof(w2n_lt hp)as HL.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yj s msg 152=Word(Yx a))in Sa;change(Yj s msg 160=Word(Yx b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yj s msg off=Word(Yx r) ->(off=152 \/off=160) ->
YbT s msg off ->YbT t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready&Ap).
pose proof(conj Ready(Yf89 s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yj in*;rewrite Keep;[exact Sr| |];rewrite Yq by(destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- apply(Yep s t hp r T Dom Byte).
intros b0 len cell Seg(C1&C2);pose proof(YiI s hp r b0 len T Seg)as Hb.
pose proof(Yet3 s hp r bs b0 len Ready Seg
(Ap _ _ b0 len(Yka bs pl rows n bo arr tx log builder fence first)Seg))as Lb.
apply Keep;lia. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
End QbMH.

Module QbMI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QBw QHu Qdc Qas QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QY QQ QJ QQm Qcp QbQ QaU Qnk QZz Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QQm Q1O Qoh Qcp Qas Qaq Qm6 QaB Qhw QY QU QZ Qly QiH QjI QeP QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import words.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE.
Import asm.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT QlI Qax Qbv QIz QN Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN QEE Qac Qcl Qbs QaR Qb9 QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QjI QFX QK4 QFp QHU QpK.


Import QMz QOc.

Import QOW QLH QJO QIE QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ Qxw QazN QOX Qas Qad Qd5 Qw2 QzD QrX QkU QaC.

Import QcW Qaq QaI Qfi QlS Qbp Qbj Qbt QaH QbG QaA QY QZ QiE QeP Qcp QiH Qb8 Qbz Qap.
Import ffi.
Import QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qcc QeQ Qb1 Qar Qe9 Qh5 Qmt Qic Qes Qcl Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qaf QbR Qje QmQ Qcr QaC QgO Qab Qgr QiX.

Import Qj5 QCE QPU QlS QbG.



Import Qn6 Qb78 Qb77 Qay6 QeH QBf Qfi Qec QCX Q8l Qty Qez QkI Qem Qbs QGO QRc Qd2.

Import Qjz.
Import QbIb QbIZ QbKB Q6y Q0L QbIa QbIY QF1 Qao Qa2 QOj QaU Qa3 Qit Qbu Qb8L ProtectedGlobal Qbv Qam Qih Qjd Q3h.
Import QbKW QV4 Qb9 QSj.


Import QaZ QaK Qll Qa6 QjK Qsx QLF Qo0 Qay QaD QPL QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT Qak QvF QgS Qgv QUq Qdu QT2 QVq.

Import QarK Quz QXo Qaa Qzz QR6 QRL QA2 Q1d Qn9 Q5H QarP QnQ QarQ Q6u.

Import QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qati Qat5 QatA Qsk Qat9 Qkp QatV Qatm Qatn QdI Qag Qww Qdf Qhv QyQ Qb59 QLv QfH Qb3I QdV QbKA Qcj QbMA QbKX Qd7 QgG Qaz Qbc QaA Qbd QcF Qbb QaI Qbt QqP Qd5 Qbj QQL QaR QN QT QJ QG QQ Qeb QbQ QeT Qad Qae Qac QU QZ QY Qdp QfK Qgf Qg0 Qi9 QBI Qdz Qgj Qc6 QaG Qqr QpF QfB Qbo QaB Qfl Qaw QvH Qlt Qah Qve Qfk QaY QiB Qcw QzI Qdn QaW QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 Q4K Q8C QaNj Qio Qlb QdM QcN Qfj Qdj QaH Qa5 QhZ QkZ QaQ QcC Qas Q9y QbMB QMo Qdc QbA QBw.
Open Scope N_scope.

 
Theorem YfwL {F}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top:word 64)(lo:N):
YkT written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s(fun _ _=>False) ->
Yby s msg ->mapped s ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall old fresh warm,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->
YcY s hp owns((old++fresh)++warm) ->
forall a,Yh9 bs tx msg((old++fresh)++warm)a ->lo<=w2n a/\w2n a+8<=w2n hp) ->
lo<=floor ->lo<=w2n arr+128 ->lo<=w2n written ->w2n written<=w2n second ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YkT written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t(fun _ _=>False) /\
Yby t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YlE s h hp H0 H)as E;subst h.
destruct(Yfw8 s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top owns X lo
M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(Yw6 s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Yda s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yx r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YB in C;apply Band;lia.
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QbMI.

Module QbMJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbV Qah Qax QaT QcG Qa9 Qbk QQ Qaf QJ Qaa QG Qby QcU QeL Qad.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJW QbI0 QUE QMo QbKb QbKa QBw QF1 Q9x Qjd QbIw Qtm QEh QgG QaR QaC QeE Qaz Qck Qca Qs5 Qa2 Qa8 QaA Qaq Qas Qar QbKg QdZ.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay Qam Qa1 Qag QQ Qaa QbC Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm Qbk QaT QeL QbE QaB QcQ QaJ.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QBw QHu Qdc Qas QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QY QQ QJ QQm Qcp QbQ QaU Qnk QZz Qax QN QT.
Import extra.
Import QN QT Qae QQ QJ QQm Q1O Qoh Qm6 Qhw QY QU Qly QiH QeP QcF Qbd QbQ Qbs QaV Qgo Qai QfD Qg5 QgX QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qb1 Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE.
Import asm.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT QlI Qax Qbv QIz QN Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN QEE Qac Qcl Qbs QaR Qb9 QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QjI QFX QK4 QFp QHU QpK.


Import QMz QOc.

Import QOW QLH QJO QIE QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ Qxw QazN QOX Qas Qad Qd5 Qw2 QzD QrX QkU QaC.

Import QcW Qaq QaI Qfi QlS Qbp Qbj Qbt QaH QbG QaA QY QZ QiE QeP Qcp QiH Qb8 Qbz Qap.
Import ffi.
Import QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qaz Qcc QeQ Qan Qar Qe9 Qh5 Qmt Qic Qkp Qes Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qaa Qaf QbR Qje QdV QmQ Qd7 Qcr QaC QgO Qab Qgr Qac QiX.

Import Qj5 QCE QPU Qhv QyQ QlS QbG.



Import Qn6 Qb78 Qb77 Qay6 QeH QBf Qdf QaQ QbQ QaW Qbb Qad QaO QaH Qec Qae Qzz QnQ QCX Q8l Qty Qez QkI Qem QGO Qd5 QRc Qd2 QbA QfH Qb3I.
Import QbIb QbIZ QbKB Q6y Q0L QbIa QBw QbIY QF1 Qa2 QOj Qve Qa3 Qqr Qlt Qit Qbu Qb8L QG Qah ProtectedGlobal Qbv Qam Qih Qjd Q3h QcN QJ QbKA.
Import QV4 QLv Qbd Qb9 Qbj QSj.

Import Qdc Qas Qfi QcW QbKX QbKD QaR QMo Qcp Qjz QnK Qcj.

Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY Qim Qav Qhq Qig QaP QfU Qwf Qxq Q6o QXD QZ QbKb QbM9 Qks QaU QPZ QaA Qa5 QfL QhZ Qb2 Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq QcB Qcw Qj0 QgK QFb Qsm QiL QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QhE Qap QQL QbKW QaI Qb8 QiE Qbz QbMD QbMC.

Import Qoo QOj QtS QbIt QbIu QaD Qa0 QUw Qp4 QtB Qb2 QbH QbIz QGR QbIy QcR Qhu QaN QbEI.
Import QmP ProtectedGlobal Qbv Qbr Qyg QjP.
Import Qa3 QaeU Qbo QaB QbME QbMD QbJ0 QV4 QSj QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qmy Q1P Qau QbI3 QbI5 QBw Q9x QbI6 QbIQ Qjd QbA Qio QbIS QbIT QbIU Q8S QbIV QcD QgI Qac Qbh QbIW Qqv Qrq QCk Qah Qce Qdz QbU Q0D QbIX QHu Qcp QQm Qdc Q88 QbIv QbIw QbIx QbJ3 QbJY QbJR QbJS QbJU Qft QbJW Qay Qdy Qfo QbJ Qa1 Qbx Qb11 QahE QaY QayJ Qb17 QSr QE4 QbE Qck QaT QzZ QcS QFl QaKg QayG Qb1A QFq Qb1C Qb1D Ql4 Qb1E Qb1F Qb18 Qb19 QbJZ QbJa Qb1G QFO QFw Qb1B Qjp QdT QayF QBT Qyq Qm6 Qo2 Qkw Qwe QNf QN QT QJ Qaf Qao Qaa Qae QbX Qab QvB QbE7 QaCv Qa2 Quu Qam QbED QXB QbEE Qad QZ QU QC0 QDz Qhw Qel Qm3 QA8 QQ QjV Qap QEI Qay8 QbEH QbE0 QaP QaK QbN QgC QdZ Qaw QcU QcH Qdx Qeq QcG QcY QaS Qalc Qax Qbl Q1B QjX Qql QG QcT Qan Qaj Qj2 Qcb Ql3 QfO QdP QhT QpP Qag QaU Qbq QbJN QbJO QbJ4 QbJ5 QAm Qbu QbJc QbJb QbJP QbJQ QaI QaA Qaq QaR Qas QaW QaQ QY Qa5 Qcl Qbs QbG QbMF QbMG Qb8 Qbz QcQ QcE Qc8 QdJ Qbk Qs5 Q0L Qci Qbj QQL.
Local Opaque Ye7.
Open Scope N_scope.

Example deleg_after_initialization:
Ye7 Yd3 ProofBatch0087.Qs5.Y1b ProofBatch0087.Qs5.Yfjf Ycs=false.
Proof. Local Transparent Ye7. vm_compute;reflexivity. Qed.

 
Theorem YfwM input ctxt s0 k(callD:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs callD ->
exists st(bs ws:word 64),reached QG.entry_call start Yem st/\reached Yem st Ycs callD/\
w2n ws+640<=w2n bs/\w2n YG<=w2n bs/\
forall p u,reached Yem st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)Yhq=Some(ValWord ws).
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _ C Good deleg_after_initialization Root)as(q&st&Q&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycsb input ctxt s0 k st D Visit)as(bs&ws&B&W&Room).
destruct(YcTC input ctxt s0 k st D Visit)as(hp&_&_& (bs' &tab&B' &_&Sp&_)).
rewrite B in B';injection B' as<-.
pose proof(YP _ _ C _ _ Visit)as Cs.
exists st,bs,ws;split;[exact Visit|split;[exact From|split;[exact Room|split;[exact Sp|]]]].
intros p u R;split.
- rewrite(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init)_ st _ u Cs(proj2 Qc8.block_pointer_after_init)R));exact B.
- rewrite(proj2(Yak _ _ workspace_table_checked Yem st _ u Cs eq_refl R));exact W.
Qed.

 
Theorem YfwN {F}(start st s z:state 64 F)(bs ws:word 64)body1 ls1 rt1 rv
bsR pl rows n bo arr tx log builder msg fence first child:
mapped start ->base_addr start=n2w sourceBase ->
w2n ws+640<=w2n bs ->w2n YG<=w2n bs ->
(forall p u,reached Yem st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)Yhq=Some(ValWord ws)) ->
reached Yem st YlH s ->reached QG.entry_call start YlH s ->
Yuh s bsR pl rows n bo arr tx log builder msg fence first child ->
QJ.entry_call s(strlit "recover_authority")[Ysk]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->
forall hp r0,Yo s hp ->YaP s hp r0 ->Yj s msg 152=Word(Yx r0) ->YRa s z(Yx r0).
Proof.
intros M Base Room Sp Keys Rs Rstart PL Enr Er hp r0 H Tr S0 c Cc.
pose proof(YP _ _(proj1 M)_ _ Rstart)as Cs.
pose proof(entry_body _ _ _ _ _ _ Cs Enr)as Id;change(body1=YkQ)in Id;subst body1.
assert(Rec:YN YlH(strlit "recover_authority")[Ysk])by(split;reflexivity).
pose proof(YbK _ _ _ _ _ _ _ _ _ Rstart Rec Enr)as Re1.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rs Rec Enr)as Re1st.
destruct PL as(RM&Links&_).
pose proof RM as(h0&_&_&_&H0&_&Lim&_&_&_&_&_&Gbs&_).
assert(Eb:bsR=bs).
{ pose proof(proj1(Keys _ _ Rs))as Kb;rewrite Gbs in Kb;injection Kb as E;exact E. }
subst bsR.
pose proof(YfwH s bs pl rows n bo arr tx log builder msg fence first child RM Links 168(or_introl eq_refl))as Above.
assert(La:Yaa(memory s)child 168=Yx r0).
{ rewrite(proj1 Links);unfold Yaa;unfold Yj in S0;rewrite S0;reflexivity. }
rewrite La in Above.
pose proof(YlE s hp h0 H H0)as E0;subst h0.
destruct(proj1 Tr)as(Bi&Wi&Si&Ri).
destruct(YcA s hp _ _ _ _ Ri Bi Si(Yx r0)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
destruct Cc as(Lo&Hi).
change(memory z c=memory(set_locals ls1(dec_clock s))c).
assert(Cl:w2n c+8<=w2n hp)by lia.
assert(Cs1:w2n YG<=w2n c)by lia.
assert(Cw:w2n ws+640<=w2n c)by lia.
exact(YfwF start(set_locals ls1(dec_clock s))c ws M Base Re1
(ex_intro _ hp(conj H(conj Cl Lim)))Cs1 Cw
(fun p u R=>proj2(Keys p u(Yn _ _ _ _ _ _ Re1st R)))_ z Er I).
Qed.
End QbMJ.

Module QbMK.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qao QgN Qa9 QrV Qt1 Qvn Qh8 QcB QZ QdN Qbc QaO QgV.
Import QDs QOV QAV Qko Qjb Qah ProtectedGlobal Qe0 Qam.
Import QagS QbJX QbJW QbHh Qnk QZz Qay Qeu QaeI QfF QaU QbHy QbJ5 QbJc Qa1 Qan Qj2 QbI1 QUE Q1B Qa2 Qtm Q9x QT QN QJ Qaf QG QQ Qaa QbE QaT Qck Qax Qbv Qzs QxK Qsh Qaw Qad Qae QU QcG QbH Qbk QbO QCL QcU QcY Qdx Qeq.
Import alignment.
Import Qao Qvn Qu9 QD4 Qa1 QyZ Qex QfE Qcb Qan QZ QgN QaO QgV QC5 QagR Qko Qj2 Qah QdN QmY QIU QEb Qagd QagS QahC QbJd QbHy Qzs.
Import words alignment.
Import SourceSemantics Parameters.
Import QXx Qbh QZ QaF Qac Qaa Qae QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam Q91 QNR QnK QeH QfH QaR Qh4 QfP Qaq Qf8 QAN Qrq QUx Qb3B QcR QdW Qb0F Qjd QbR Qg7 Qa3 Qad QbA Qbb QI3 QI9 QtT Qb3C Qb3D Qb3E Qb3G Qbc QiD QbG.
Import Base.
Import Qhu QaP Qab QbEI QmP Qbr Qbg QcD Qaw Qyg Qdy QjP Qac Qaj Qa3 Qfo QaeU Qbo QaB QbJ QGY Q1B QcF Qbd Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl QCb Qbb Qb1.

Import QcW Qaq QaI Qfi QlS Qbp Qbj Qbt QaH QbG QaA QY QZ QiE QeP Qcp QiH Qb8 Qbz Qap.
Import panSem.
Import QBw Qdc QbA Qa5 Qjd QF1 QbQ QaU Qnk QZz Qax QN QT Qae QQ Qag Qac QJ QQm Q1O Qoh Qas Qm6 QaB Qhw QY QU Qly QiH QeP Qbs Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE.
Import asm.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import list.
Import alist.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT Qb8 Qbz Qap QlI Qax Qbv QIz QN Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN QEE Qac QaA QbG Qcl Qbs QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt.

Import QOW QLH QJO QIE QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ QaI Qxw QazN QOX Qaq Qas Qad Qd5 Qbj Qw2 QzD QrX QkU QaC.
Import ffi.
Import QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qcc QeQ Qan Qb1 Qar Qe9 Qh5 Qmt Qic Qes Qcl Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qaf QbR Qje QmQ Qcr QaC QgO Qab Qgr QiX.

Import Qj5 QCE QPU QlS QbG.



Import Qn6 Qb78 Qb77 Qay6 QeH QBf Qec QCX Q8l Qty Qez QkI Qem Qbs QGO Qd2 QbA Qjz.
Import QbIb QbIZ QbKB Q6y Q0L QbIa QBw QbIY QF1 Qao Qa2 QOj Qve QaU Qa3 Qqr Qlt Qit Qbu Qb2 Qb8L QG ProtectedGlobal Qbv Qam Qih Qjd Q3h QcN.
Import QbKW QV4 QSj.


Import QN QT QU QaZ QaK Qll Qa6 QjK Qsx QLF Qaw QQ Qo0 Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QJ Qbo Qac QgS QbQ QcC QaH Qgv QZ QUq Qdu QT2 QVq.

Import QarK Quz Qlb QXo Qaa Qzz QR6 QRL QA2 Q1d Qn9 Q5H QarP QnQ QarQ Q6u.

Import QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qah Qati Qat5 QatA Qsk Qat9 Qkp QatV Qatm Qatn QdI Qag Qww Qdf Qhv QyQ Qb59 QLv QfH Qb3I QdV QbKA Qcj QbMA QbKX Qd7 QgG Qaz Qbc QkZ QaA Qbd QcF Qbb Qaq Qas QaI Qad Qa5 Qdc Qbt QaW Qae QbMB Qd5 Qbj QaR Qb9 QaQ Qfi QXD Q9y QRc QqP QiE Qcp QQL QbJf QbMH QGY QbJd.
Open Scope N_scope.

Example witness_names_checked:
forallb(fun key=>call_global_check key(preserves_key key 14)YvI)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YfwO {F}(e t:state 64 F)o:
code e=Yi ->evaluate(YvI,e)=(o,t) ->
forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)witness_names_checked key I)as Check;cbv beta in Check.
exact(YbG key _(Ybx key 14)YvI Check e t o C Run).
Qed.
End QbMK.

Module QbML.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau.

Import QiY QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import Qah Qcv Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw Qql Qu9 QgN Qzs Q3F QyZ Qex QfE QaO Qa1 Qkw QqE Qwe QaU.
Import list.
Import extra.
Import QaEu QCL Qi1 Qbv Qam QY QQv Qbw.
Import panSem panProps.
Import QT QN QJ Qaf Qao QgN Qa9 QrV Qax Qck Qt1 Qvn Qh8 QcB QG Qaa QQ QdN Qbv QU Qbc QaO QgV Qae QC3 QbI QxK Qai QbH Qyp Qva QfW Qu9 QiW QC8 QQj Qbw QQv Qi1 QaL Qaj QaYS Qf8 Qav QZ Qad Qau.
Import SourceSemantics.
Import Qy9 QQj QQv Qbw Qah Qb7 QY QaU Qrq QaEx Qkw Qab Qcw QaYT Qcz QfW QT QN Qaf QG QQ Qaa QbE QaT Qck Qax Qbv QxK Qsh Qaw Qad QU QcG QbH Qbk QbO QCL QcU QcY Qdx Qeq QbHh Qagd QC8 QC3 QbI Qeu QaO Q2X Qwn Qa7 QaeI QbJd Qav Qva QaMl Qyp QDV Qao Qae Qzs Qch Qu9 QJ.
Import words alignment.
Import SourceSemantics Parameters.
Import Q91 Qv7 QnP QyC Qqv QPY QcR Qce QI7 QOD Qts QbZ Qbn QoA QnK QeH QfH QBD QiC QcJ QiI QaR QIp QbJh Qh4 Qar QgE QfP Qe3 QdQ Qks QWn QDQ Qg7 Qabt Qeh Qb7 Qdk QaL Qfc Qbh Qbi Qcf Qa3 QzG Qb3E QbJp QE7 QEp QbJo QbJr Qgj QxU Qb3O Qd0 QgZ QDn QS7 QaF QbJs QacD QQE QGY Qrq QAN QI3 QI9 QbJt QXC QbK9 QbHx QbK0 QbK2 QbJy QacN QQv Qbw QLw QbJv QbJu QbJx QK0 QtT Qb3F QOj Q6c QUE Qtm Qjs Qbq Qc0 QNU QbKC Q8S QCk Qbu QMo.


Import QaV Qgo Qai QfD Qg5 QgX.
Import Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO QdN Qdx QcY ProtectedGlobal Qby Qco.
Import Qa9 Qf2 QbH QfC Qa1 Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 QbN Qaj QcT Qey Qbd Qd2 QaQ Qdp QG Qc6 QdS QeK QcC Qek Qau Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn QhC Qhx Qhy Qge QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qaz Qfx Qfe Qca QeR Qes Qf3 QaC QaW Qdz QFL QCb.

Import QcW QlS Qbp QaH QbG.

Import QPZ QfL QhZ Qb2 Qcl QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy QcB Qcw Qj0 QgK QFb Qsm QiL QOg QIl Qf7 Qgg QacH QiW Qf8.

Import QBw Qdc QbA Qa5 Qjd QF1 QbQ QaU Qnk QZz QN QT Qae QQ Qag Qac QJ QQm Q1O Qoh Qas Qm6 QaB Qhw QY QU Qly QiH QeP Qbs Qfi Qbz QoX Qcp QCJ Qbb QaA QaI Qad QZ QaAm Qaco QjI QZe QAR Qbj Qaq QhE Qap Qb9b Qb9 Qb8 QdH Qk3 QbJ1 QHu QiE QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import finite_map alist.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QJ Qao QU QAE Qae Qaw Qa1 QiZ QdI QbD QjV Qel QtB QdZ QcH QlH.

Import Qcb Qpc QfE Qex Qan QeV Qii QnA Ql4 Qak QhP Qbg QEy QKZ Qbd QGW QGa QAT Qb8 Qbz Qap QlI Qax Qbv QIz QN Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz QiH Qab QIN QEE Qac QaA QbG Qcl Qbs QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QQ QaB QC6 QMK QzW QHk Qyw Qnw QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt.

Import QOW QLH QJO QIE QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QOC QAZ QaI Qxw QazN QOX Qaq Qas Qad Qd5 Qbj Qw2 QzD QrX QkU QaC.
Import ffi.
Import QbJ QcX Qdt Qka QyI Qcc Qbf QcC Qax Qb0c Qb0f Qb0e Qb0t Q1P Qan QcH QdU QcY Qdx QcG QaM Qds Qcb QaN Qaw Q4L Qeq QaD QvE Qn1 Qa0 QbL QbQ Qgb Qa7 Qdd QcU Qam QiK QqZ Qb1m QE5 QiS Qamn Qjd Qay Qio QcN QarV QiE QbKD QazO QXD QbKE Qd5 QeP QHu QzR Qar QAz QbA QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 Qdv QoK Qh5 Qe9 QkX QbR QawB QGu Qez.

Import QZa QeH Qb3g Qty Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI Qaw7 QfZ Qje QdV QkI Qdf QqK QYV Qhv QnQ QA2 QC9 Qah Qaf Qab Q2c QVD Qaw8 QAy Qb4E Qas QlS Qa5 Qato QhZ Qbj QfL Qaq Qad QJ QY Qae QaH Qaa Qac QQ QG QN QT QU QaO QFp QpK Qoh QIw QHI QJC Qfj Qdz Qfi Qnw Qb2t Qb4F.

Import QwK QaR QaI QaA QCE Q2v Qcj QbG QCS Q42 Qb2 QdA QRS Qn6 QbKJ Qb4G Qcp Ql2 QoX QbKK QbKL QLv Qjz Qj5 Q6o QbKM Q1O Qb9 QnK QYQ.
Import pan_commonProps.
Import Qcc QeQ Qb1 Qar Qe9 Qh5 Qmt Qic Qes Qcl Qnl QkX QeR Qyk Qkk QB1 QlP QNM Qje QmQ Qcr QaC QgO Qgr QiX.

Import Qj5 QCE QPU QlS.




Import Qn6 Qb78 Qb77 Qay6 QBf Qec QCX Q8l Qty Qez QkI Qem Qbs QGO Qd2.


Import QbIb QbIZ QbKB Q6y Q0L QbIa QbIY QOj Qit Qb8L Qih Q3h QV4 QSj.


Import QcW QbKW QbKD Q6o Qjz QbKb QbM9 Qks Qb8 Qbz QXx QaF QPY Q8M Qdk QnP Qbw QQv QbZ Qd9 Qdd Qc0 Q91 QNR QnK QeH Qh4 QfP Qf8 QAN QUx Qb3B QcR QdW Qb0F QbR Qg7 QI3 QI9 QtT Qb3C Qb3D Qb3E Qb3G QiD QbG Qhu QaN QbEI.
Import QmP ProtectedGlobal Qbv Qbr Qyg QjP.
Import Qa3 QaeU QGY QaZ Qll Qa6 QjK Qsx QLF Qo0 QaD QPL QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT Qak QvF QgS Qgv QUq Qdu QT2 QVq.

Import QarK Quz QXo Qzz QR6 QRL QA2 Q1d Qn9 Q5H QarP QnQ QarQ Q6u.

Import QatE Qasn QatF Qat1 QatG QatH QatJ QatI QatP QatU QatX Qata Qath QAy QeG Qati Qat5 QatA Qsk Qat9 Qkp QatV Qatm Qatn QdI Qww Qdf Qhv QyQ Qb59 QLv QfH Qb3I QdV QbKA Qcj QbMA QbKX Qd7 QgG Qaz Qbc QaA Qbd QcF Qbb QaI Qbt Qd5 Qbj QaR Qb9 Qfi QXD QRc QqP QiE QQL Qeb QeT Qdp QfK Qgf Qg0 Qi9 QBI Qgj Qc6 QaG Qqr QpF QfB Qbo QaB Qfl QvH Qlt Qve Qfk QiB Qcw QzI Qdn QaW QeK Qek Qno Qgb Ql2 QcE Q7D Q8B QHj Qb2 QfL Q73 Q4K Q8C QaNj Qlb QdM QcN Qfj Qdj QaH.

Import QhZ QkZ QaQ QcC.

Import Q9y QbMB QMo QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qmy Q1P Qau QbI3 QbI5 QBw Q9x QbI6 QbIQ Qjd QbA Qas Qaq Qio Qa5 QbIS QbIT QbIU Q8S QbIV QcD QgI Qac Qbh QbIW Qqv Qrq QCk Qah Qce Qdz QbU Q0D QbIX QHu Qcp QQm Qdc Q88 QbIv QbIw QbIx QbJ3 QbJY QbJR QbJS QbJU Qft QbJW Qay Qdy Qfo QbJ Qa1 Qbx Qb11 QahE QaY QayJ Qb17 QSr QE4 QbE Qck QaT QzZ QcS QFl QaKg QayG Qb1A QFq Qb1C Qb1D Ql4 Qb1E Qb1F Qb18 Qb19 QbJZ QbJa Qb1G QFO QFw Qb1B QdJ Qjp QdT QayF QBT Qyq Qm6 Qo2 Qkw Qwe QNf QN QT QJ Qaf Qao Qaa Qae QbX Qab QvB QbE7 QaCv Qa2 Quu Qam QbED QXB QbEE Qad QZ Qci QU QY QC0 QDz Qhw Qel Qm3 QA8 QQ QjV Qap QEI Qay8 QbEH QbE0 QaP QaK QbN QgC QdZ Qaw QcU QcH Qdx Qeq QcG QcY QaS Qalc Qax Qbl Q1B QjX Qql QG QcT Qan Qaj Qj2 Qcb Ql3 QfO QdP QhT QpP Qag QaU Qbq QbJN QbJO QbJ4 QbJ5 QAm Qbu QbJc QbJb QbJP QbJQ.

Import QbJF Qyq QbJJ QbJM QbJI QPr QbJB QbJD QbEF QbDx QbDw QbEC Qdc QQm Qhw Qcp QbQ Qoh Qib Qly Qag QlS Qfi Qb70 Qbt Qbb QaH Qax6 QqE Qwe Qcv QiY QaM Qdy Qbl QfM QhT Qqe Qcs QbN Qft QfO QaS QbV Qa9 Qby QcU QbI0 QMo QbKa QBw QF1 QbIw QEh QgG QaC QeE Qau Qaj Qaz Qca Qa8 Qar QbKg Qx8 Qjp Qdm QeL QaB QaJ Qk2 QqA QIT QFQ Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR Qim Qav Qhq Qig QaP QfU Qwf Qxq Q6o QXD Qap QbKb QbM9 Qks QbKW QiE QbMC Qoo Qalc QcH Qel QdZ QOj QaN QtS QbIt QpP QbIu QaD Qa0 Qjd QUw Qp4 QtB Qab Qac QbEI Qb2 QbIz QGR QbIy QcR Qm6 QbME QbMD QbJ0 QHu QV4 QSj QaI QaA Qaq QaR Qas QaW QaQ QY Qa5 Qcl Qbs QbG QbMG QcQ QcE Qc8 QdJ Qs5 Q0L Qbj QbMI Q9y QbMF QbJN Q88 QRx QbA Qci QQL Qb8 Qbz Qjz.
Import QDs QOV QAV ProtectedGlobal Qe0 Qam.
Import QbJX QbJW Qnk QZz Qay Qeu QaeI QfF QaU QbJ5 QbJc QcY Qdx QbI1 QUE Q1B Qa2 Qtm Q9x QT QN QJ Qaf QG QQ Qaa QbE QaT Qck Qax Qbv QxK Qsh Qaw Qad Qae QU QcG QbH QbO Qao Qvn Qu9 QD4 Qa1 QyZ Qex QfE Qcb Qan QZ QgN QaO QgV QC5 QagR Qko Qj2 Qah QdN QmY QIU QEb Qagd QagS QahC.


Import QbMH QGY Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd Qjb Qh8 Qj0 QbMJ QQl QbJf QbMK QbHh QbJd QbHy Qzs QcB QaYV QbJe QfW Qva.
Open Scope N_scope.

 



Import QbHy Qzs QbJd.
 
Lemma YfwP {F}(start en:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YvI en ->
forall v,reached(Yh guestFn_ws_get_account_optional)en YJN v ->
Yb4 v Yc8 Yc7 YG.
Proof.
intros M B Re v P;exact(proj2(Yfn8 start v Qzs.YJN M B eq_refl(Yn _ _ _ _ _ _ Re P))).
Qed.
End QbML.

Module QbMM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QxK Qiq Qbg QbHh QbEg QbHa QbHw QT Qah Qax Qb98 QRu Qzu Qan QcY Qdx Qva Qh3 Qj0 Qt1 QQ Qab Qai Qcz QfM QiA Qaf QfW Qao QJ QaV Qag QJ8 Qaa QN Qa2 QG QKJ Qav Qae QbJg QbML QC3.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Local Definition leaf_site:=Y1a(strlit "ws_account_leaf").
Local Example leaf_excluded:
forallb(YaG leaf_site YlV)(functions guestAst)=true/\
forallb(YaG leaf_site Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example nibble_same:
forallb(Qah.entry_ok YOy Yf5O)(functions guestAst)=true/\
Qah.keeps_key YOy Yf5O YvI=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YfwQ input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YvI s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->
YlB sp(globals s) ->lower<=clock t ->
evaluate(YvI,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Arena:Y8 s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(YkR leaf_site start s YvI lower(proj1 leaf_excluded)(proj2 leaf_excluded)
eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp&fp&top& (H&_) &_&L&_).
destruct(Ycwx input ctxt s0 k sys YvI s D Sys Path)as(bs&nib&G&N&Below).
assert(Nib:forall p u,reached YvI s p u ->FLOOKUP(globals u)YOy=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(Yak _ _(proj1 nibble_same)_ _ _ _ C(proj2 nibble_same)A));exact N. }
assert(Fl:YjA(Yks 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n YG<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n Yz<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n Yz).
{ destruct(YGW input ctxt s0 k sys D Sys)as(b0&Bg&All).
destruct(All _ _ Path)as(G' &_);rewrite G in G';injection G' as<-.
rewrite Base in Bg;injection Bg as<-;exact BsBound. }
refine(Yfot s t a nib _ 0 C ltac:(lia)ltac:(lia)Top Nib Fl
(YfwP start s M B Root)_ Run Logic.I).
refine(witness_decoder_high start s a sp M B(YZg input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(Ywc _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(YkR YG5 start u YvO lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem YfwR input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)s ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->
YlB sp(globals s) ->lower<=clock t ->
evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Path))as C.
cbn[Yh guestFn_ws_storage_root_of body]in Run.
destruct(Ywr _ s s t _ _ _ _ _ v(lr0 _ _)Run)
as(b&ls&rt&val&z&last&En&Body&L&Post& ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YvI,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys YvI(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_=>
pose proof(Yf5 _(YbQ 8)q ltac:(vm_compute;reflexivity)
y last _(Yc2 _ _ _ _ C L)Post)as Data;
change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)
end.
exact(YfwQ input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.

Definition YfwS {F}(x:state 64 F)sp lower floor:=
forall site y args b ls rt z v,
lreach YIY x site y ->YN site(strlit "ws_storage_trie")args ->
QJ.entry_call y(strlit "ws_storage_trie")args b ls rt ->
YlB sp(globals y) ->lower<=clock z ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
Yu2 y z floor.

Theorem YfwT input ctxt s0 k sys x t sp lower v base floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YIY x ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->
YlB sp(globals x) ->lower<=clock t ->
evaluate(YIY,x)=(Some(panSem.Return v),t) ->
scratchStart<=floor ->w2n sp<=floor ->
YfwS x sp lower floor ->Yfil x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Path))as Mx.
pose proof(YfhY x y YIY sp site Mx Ptr(proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ At)(QiA.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(YaO _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K(N.le_trans _ _ _ Time T)Body)].
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(Yc2 _ _ _ _(proj1 Mx)At)En Fn)as ->.
intros a A;exact(YfwR input ctxt s0 k sys _ z sp lower val base D M B Sys
(Yn _ _ _ _ _ _ Path Call)U P Base Limit K(N.le_trans _ _ _ Time T)Body a
(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End QbMM.

Module QbMN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qiq QbHa QbHd QT Qax Qh3 QQ Qab Qai Qcz QfM QiA QJ Qaa QN Qa2 QG Qaqe QbHX Qad Qav QcL QJ8 QbMM.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.

Definition YfwU {F}(h:state 64 F)(rec:word 64)lower:=
forall x z v sp,reached(Yh guestFn_op_sload)h YIY x ->
YlB sp(globals x) ->w2n sp<=w2n rec ->
evaluate(YIY,x)=(Some(panSem.Return v),z) ->lower<=clock z ->
YfwS x sp lower(w2n rec).

Example trie_entry_excluded:
forallb(YaG Yfh6 YlV)(functions guestAst)=true/\
forallb(YaG Yfh6 Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition YfwV {F}(h:state 64 F)lower:=
forall en z v,reached(Yh guestFn_op_sload)h YvM en ->
evaluate(YvM,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
exists hp ws item,Yo en hp/\sourceBase<=w2n ws/\YbU en hp ws item.

Theorem YfwW {F}(start h:state 64 F)rec lower:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_op_sload)h ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
YfwV h lower ->YfwU h rec lower.
Proof.
intros M Base H U P Cache x t r sp At Ptr Bound Run Time site y args b ls rt z v L Here En K T Body.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H Site))as My.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(QiA.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ H Call)as Path.
destruct(Cache e z v Call Body T)as(hp&ws&item&Heap&Low&Ready).
assert(A:Y8 e).
{ refine(YkR Yfh6 start e YvM lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0&fp&sp0&Pt&O).
assert(E:Yo e h0)by exact(proj1 Pt).
unfold Yo in E,Heap;rewrite Heap in E;injection E as<-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a High;exact(Yfhw e z hp fp sp ws item v(path_mapped _ _ _ _ M Path)
Pt O Low Ready Body a(N.le_trans _ _ _ Bound High)).
Qed.
End QbMN.

Module QbMO.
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
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import QT QN QJ Qaf QG QQ Qaa QbE QaT Qck Qax Qbv Qzs QxK Qsh Qaw Qad Qae QU QcG QbH Qbk QbO QCL Qcw QcU Qzo QcY Qdx Qeq QeS QnF QaZ Qim QbJ Qdo QbK Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3 QaP QbL Qk7 QoE Qnb QaK QfR Qdl QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 QdY QcX Qn3 Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qoj QpY QpX.
Import QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM QbX Qbu Qah Qqh Qor QqD QvE QMm QiO Qft QyH QqZ Qql QuX Qf8 Qwz Qu9 QgN Q3F QyZ Qex QfE QaO Qkw QqE Qwe QaU QaEu Qi1 Qam QY QQv Qbw Qa9 QrV Qt1 Qvn Qh8 QcB QdN QgV QC3 QbI QC8 Qai Qyp Qva QfW QiW QQj QaL QaYS Qy9 Qb7 Qrq QaEx Qab Qcz Qeb QbQ QaQ QcC QeT Qac QaH Qaq Qfj Qdp QfK Qgf Qgb Qg0 Qdj Qi9 QBI Qdz QdM QcN Qgj Qc6 Qqr QpF Qlt QfB Qbo QaB Qfl QvH Qno Qb2 Qve Qfk QaY QiB QzI Qdn QaW QgI QcD Qbg QeK QdP QjD Qjp QaCw QrR Qbd QbD QaEp QaEt QAN Qby QaYP QT1 QeL QwF QlK QNQ Qcd QcL Qm1 Qcq QaS Qfz QdE QaWu QCr Qb3M Qbs Qaan QaA QaV Qgo QfD Qg5 QgX Qe0 Qfh Qdu Qco Qf2 QfC QbC Qdb Qfs Qf1 Qdi QeB Qbx Qa7 Qey Qd2 QdS Qek Qdm Qc8 QcE Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA Qdc Qa5 QfL QhZ Qcl QfZ Qbt Qb1 Qgm QcF QiM Qkc Qdy Qf7 Qgg Qj0 QgK QcW Qbj QaI Qara QeP Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL Qarr QuD Qaru Qarh Qarg Qarl Qarm Qaqe Qarn QaeI Qeu QdT Qih Qoh Qg1 QlC QgT Qdd Qbf Qbi Qlf QgS Qml Qmm QlE Qjn QhN Qmj Qib QlV Qms Qku QlO Qmu Qmv Ql0 QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p Qlb QaY0 QkH QlA Qhq QaY1 QaY2 QfV QaCE QarS QMJ Qyw QbR QkX Qfi QlS Qatp Qau8 Qc5 Qgv QqY Q6F QcK QfU Q5d Qoe QsC Qaqg Qll Qsx Qf0 Q4i Qfd Q65 Qdt Qacn Qaqi QNZ Qaqj QeG Q57 Qars Qxb Qasq QzS Qau6 QFJ Qau7 Qasr Qarv QLb Quz QKg Qarw QaYG QpK QZe Ql3 Qq2 QzJ QDm QEd QDC QmA Qhm QTv Qit QaE QjK QLF Qo0 QPL QUK QU1 QyP QSQ Qtv QFT QvF QRL QUq QT2 QR6 QVq Qsk QU5 Qiw QKJ Q8i QrC Qa0a Qa0L Q4Z Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q7v Q3M Qwl Qo9 Qa11 Qe5 Qa0W QfG QzH QaHk QfF QaE1 QOI Qvy QaE2 Q3f QaE3 QWv QaER QgM QF2 Qqu Q8z QaES Qn8 QaCL QXl QaET Q7D Q8B QHj Q73 QkZ Q4K Q8C QaNj Qb9 Qcj Qkj QwI Qnv QeX QbS Qmk QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 QoT QyD QO0 QKT Quy QR4 QRt QSd QSe Qys QLq Qsp QPj QRX QxG QSI QsT QSf QTf QlP QJn QTb QgD QQc QIX QKe QTq QTi QTc QSV QyE QB7 Qkk QHQ QVG QVH QCJ QTE QV2 QWm QWb QoX QDq QW9 QV3 QW0 QabT QRZ QXI Q3h QUT QabZ Qabd Qaba QoK Qn4 Qeg QPF Qt6 QP3 QRI QHD Qa4 QsB QQB QaAr QaAz QaJS QaJb QMS QaJZ QaJc QaJd QaJe QaJg QaAx QaJf QaAu QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QaZP QaZQ QaZR QX4 QaJm QaJp QaZT QaZS QaZU QaBs Q5C Qaar Qaat Qaau QWa QaZn QaZi QaZb QaZe Qaav QaJT Qaaw Qaax Qab0 Qgx Qky QjW QaXF Qiq QSL QmY QDh QIU QaXx Qah4 QqU Qaxi Qaxk Qaxm Qaxo Qaxl Qaxp QaNI QAK Qvg Qph Qpe QLa QK5 QpJ Qxp QLT QLN Q8x Qcx Qann QaXV Qbh Q7I QaWv QuS Qaxr QbHX QaWt QaVG Qaxn QRY Qaum QQ7 QatS QVJ QVQ QVX QW2 Qawc Qmn Qte Q6G QIw QZD Qnq Qawa QatN Qasz QpT QBa Qawb QarI Q0Y QiH Qhw Q0I Qawf QPP Q7Q QNA Q9E QaB8 Q23 QaBC Q4J Q2O QaB7 Qy7 Qc9 QaCb Q0E Q2V Q2F Q3Z Q3P Q5A Q5B Q6N QLe Q1F QZc QY7 QaCM QaC6 QaCQ Q5N QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QabF QaCc QabG Q7O Q9N QabE QabH Qab2 Qab3 QabA QabB QabI QaCd QaCh QaZz QabJ QabK QaBo Qwd QA6 QN0 QYL Q4g QabL Qawg QawZ QaC8 QaCF QIH QLY QaCK QQM QaCf QawY QabM QawV Q86 QawU Qaxa Qn9 Qv6 QrM Qaxb Qpv Q7C QaEd QaE5 QBv QarJ QXo QaDh QQk QOF Qnu Qaxc Qaxd Q1d QAy QcI Qa2b QrJ QsP QmW QZy QZK Qe6 Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw QhV Qaxf QdL Qaxg Qaxh Qaxj Qaxt Qaxs Qaxu Qaxv Qaxw Qaxy Qaxx QnM Qaxz Qay0 Qay1 Qay2 Qay3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YfwX:=Eval vm_compute in grow_preparation 18
(List.map strlit["ws_storage_root_of";"memeq";"htab_get";"decode_witness_to_mpt";"htab_set";"heap_mark";"alloc";
"keccak256";"trie_lookup";"heap_release";"rlp_decode_fully";"u256_from_be"]).
Definition YfwY f:=existsb(fun k=>bool_decide(f=k))YfwX.
Example cache_free_checked:
forallb(YaG Yfh6 YfwY)(functions guestAst)=true/\Yfh6 YvM=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Lemma YfwZ {F}p(s u:state 64 F):
code s=Yi ->excludes_site Yfh6 YfwY p=true ->reached p s YvM u ->False.
Proof.
intros C X R;pose proof(YaT Yfh6 YfwY(proj1 cache_free_checked)p s YvM u C X R)as Bad.
rewrite(proj2 cache_free_checked)in Bad;discriminate Bad.
Qed.

Lemma Yfwa {F}(s t:state 64 F)g e:evaluate(If g(panLang.Return e)Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E].
Qed.

Local Lemma entries_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YD2;eassumption]]. Qed.

Local Lemma storage_get_binding:Yco=
DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.

 
Theorem Yfwb input ctxt s0 k sys before cache h lower ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco before ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->
Yo before h ->w2n h<=w2n Yz ->YbU before h ws item ->
lower<=clock(snd(evaluate(Yco,before))) ->
reached Yco before YvM cache ->
exists h',Yo cache h' /\YbU cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&e&No&_)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs&_&Lookup&_)end.
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(YxR,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in*end.
assert(C1:code en1=Yi)by exact Cb.
unfold YxR in Tail,R1;cbn[Yh guestFn_ws_get_storage body]in Tail,R1.
 
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(p1&u1&E1&T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(YfwZ _ _ _ _ _ T1);
first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YfwY f=true)by(vm_compute;reflexivity);
exact(Yeq _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A)end]].
match goal with
|Enter:QJ.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in*;set(z0:=y)in*
end.
pose proof Enter1 as(vs1&_&Look1&_).
assert(RootDecl:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite<-Eb in RootRun;change(evaluate(Yh guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))
before(Yh guestFn_ws_storage_root_of)e0).
{ rewrite<-Eb in Enter1;refine(Yn _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite<-storage_get_binding in R2.
destruct(YeqN input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(Yn _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(YwB before e0 h ws item eq_refl WC)RootRun Clock)as(stop&Hz&Bz&Wz&_).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in*end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=Yi)by exact(proj1(YQ _ _ _ _ RootRun Me0)).
 
destruct(Ya2 _ _ _ _ T1)as[(Bad&_)|(p2&v2&E2&T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(YfwZ _ _ _ _ _ T2);
first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YfwY f=true)by(vm_compute;reflexivity);
exact(Yeq _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A)end]].
match goal with
|Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in*;set(z2:=y)in*
end.
pose proof Enter2 as(vs2&_&Look2&_).
assert(EqDecl:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps&sh&EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite<-Eb2 in EqRun.
assert(EqFr:Yl z2=Yl e1)by exact(Y0J e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in*end.
assert(Cu2:code u2=Yi).
{ change(code(Yl u2)=Yi);change(code(Yl z2)=Yi);rewrite EqFr;exact Cu1. }
 
destruct(Ya2 _ _ _ _ T2)as[(Bad&_)|(p3&v3&E3&T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(YfwZ _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(Yfwa _ _ _ _ Skip)as Same;subst w end.
 
destruct(Ya2 _ _ _ _ T3)as[(Bad&_)|(p4&v4&E4&T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(YfwZ _ _ _ _ _ T4);
first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YfwY f=true)by(vm_compute;reflexivity);
exact(Yeq _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A)end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4&_&Look4&_).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate Look4].
assert(Fr:forall x,Yl x=Yl u2 ->Yl x=Yl z0).
{ intros x Ex;rewrite Ex;change(Yl z2=Yl z0);rewrite EqFr;reflexivity. }
destruct(Ya2 _ _ _ _ T4)as[(_& <-)|(p5&v5&E5&T5)].
- lazymatch goal with|-exists _,Yo ?c _/\_=>
assert(F0:Yl c=Yl z0)by(apply Fr;reflexivity);
exists stop;split;[change(Yo(Yl c)stop);rewrite F0;exact Hz|exact(YwB z0 c stop ws item F0 Wz)]end.
- exfalso;unfold YvM in E5;cbn[Yh guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(YfwZ _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.

 
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
End QbMO.

Module QbMP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qao Qam Qax Q2b Qaqe QbHX.

Definition Yfwc(p:prog 64):=
Yfh6 p||
match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>
bool_decide(f=strlit "ws_get_storage") &&negb(bool_decide(p=Yco))
|_=>false end.
Definition Yfwd f:=negb(bool_decide(f=strlit "ws_storage_trie")).
Definition Yfwe:=excludes_site Yfwc Yfwd.
Definition Yfwf(d:funname*(list(varname*shape)*(prog 64*shape))):=
bool_decide(fst d=strlit "ws_get_storage")||YaG Yfwc Yfwd d.
Example checked_reader_table:forallb Yfwf(functions guestAst)=true.
Proof. vm_compute;match goal with|-context[?d(?a= ?b)]=>destruct(d(a=b));[reflexivity|congruence]end. Qed.

Lemma Yfwg fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb Yfwf fs=true ->
f<>strlit "ws_get_storage" ->Yfwd f=true ->Yfwe b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold Yfwf,YaG in T;cbn[fst snd]in T;rewrite A in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.

Lemma Yfwh {F} p(s:state 64 F)f args b ls rt:
code s=Yi ->QJ.entry_call s f args b ls rt ->YN p f args ->
negb(Yfwc p)=true ->Yfwd f=true ->Yfwe b=true \/p=Yco.
Proof.
intros C(vs&_&L&_)Here Good A.
destruct(decide(f=strlit "ws_get_storage"))as[->|N].
- right;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[_ Test].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];
change(bool_decide(strlit "ws_get_storage"=strlit "ws_get_storage"))with true in Test;
rewrite Bool.andb_true_l in Test;apply Bool.negb_false_iff in Test;now apply bool_decide_spec in Test.
- left;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yfwg _ _ _ _ _ D checked_reader_table N A).
Qed.

Lemma Yfwi {F} p(s:state 64 F)q u:code s=Yi ->
child_run p s q u ->Yfwe p=true ->Yfwe q=true \/p=Yco.
Proof.
intros C Step;destruct Step;unfold Yfwe;cbn[excludes_site];intros Q;
try solve[left;exact Q];apply andb_true_iff in Q as[Good Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;left. clear Good;destruct(negb _);tauto.
- apply(Yfwh(panLang.Call kind f args)_ _ _ _ _ _ C H(conj eq_refl eq_refl)Good).
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(Yfwh(DecCall key sh f args q)_ _ _ _ _ _ C H(conj eq_refl eq_refl)Good);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.

Theorem Yfwj {F}(h en:state 64 F):
code h=Yi ->reached(Yh guestFn_op_sload)h YvM en ->
exists before,reached(Yh guestFn_op_sload)h Yco before/\
reached Yco before YvM en.
Proof.
intros C R;assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->
Yfwe p=true \/exists before,reached(Yh guestFn_op_sload)h Yco before/\
reached Yco before p u).
{ intros p u Site;induction Site;[left;vm_compute;reflexivity|].
destruct IHSite as[Safe|(v&At&Within)].
- destruct(Yfwi _ _ _ _(YP _ _ C _ _ Site)H Safe)as[S| ->];[left;exact S|].
right;eexists;split;[exact Site|eapply reached_child;[apply reached_root|exact H]].
- right;exists v;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.

Import SourceSemantics Parameters.
Import QbMN QbMO Qcd QQ QG Qai Qab Qad Qae QcL Qan QaV Qaa.

Definition Yfwk {F}(start h:state 64 F):=
forall before,reached(Yh guestFn_op_sload)h Yco before ->
exists hp ws item,Yo before hp/\w2n hp<=w2n Yz/\
Ya9 start ws/\YbU before hp ws item.

Theorem Yfwl input ctxt s0 k sys h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->
reached main sys(Yh guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
Yfwk start h ->YfwV h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(Yfwj h en(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys At))Cache)
as(x&Mark&Tail).
destruct(Before x Mark)as(hp&ws&item&Heap&Limit&Work&Ready).
pose proof(Yn _ _ _ _ _ _ At Mark)as Site.
destruct(Yfwb input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready
(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Tail)as(next&H&R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End QbMP.

Module QbMQ.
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
Import QbU Qao QN QT QJ Qaf Qax Q4A QjD Qa2 QaF QQO Q8s QZq Qaa Qzu QbE7 Q2b QbEi Qci Qh3 QcM QbMP QZ5 Qcd Qby Qaz Qa8 QQ QcL.

Definition world_mark:=Y1a(strlit "ws_get_storage").
Definition read_helpers:=Eval vm_compute in grow_preparation 20(source_callees Yfv).
Definition read_member:=Ydr read_helpers.
Definition Yfwm:=Eval vm_compute in grow_preparation 20
(List.filter(fun f=>negb(bool_decide(f=strlit "get_storage")))(callees(Yh guestFn_op_sload))).
Definition Yfwn:=Ydr Yfwm.
Example storage_scope_checks:
forallb(YaG world_mark read_member)(functions guestAst)=true/\
forallb(YaG(fun _=>false)read_member)(functions guestAst)=true/\
excludes_site(fun _=>false)read_member Yfv=true/\
forallb(YaG world_mark Yfwn)(functions guestAst)=true/\
forallb(fun f=>bool_decide(f=strlit "get_storage")||Yfwn f)(callees(Yh guestFn_op_sload))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yfwo {F}(h y:state 64 F):
code h=Yi ->reached(Yh guestFn_op_sload)h Yco y ->
exists site x args ls rt,lreach(Yh guestFn_op_sload)h site x/\
YN site(strlit "get_storage")args/\
QJ.entry_call x(strlit "get_storage")args Yfv ls rt/\
lreach Yfv(set_locals ls(dec_clock x))Yco y.
Proof.
intros C At.
destruct storage_scope_checks as(M&G&B&Outside&All).
destruct(YfWv _ _ _ _ At)as[L|(site&x&f&args&b&ls&rt&L&Here&En&Rest)].
{ exfalso;refine(YmZ _ _ _ _(strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")]_ L(conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(Yc2 _ _ _ _ C L)as Cx.
pose proof(YJU _ _ _ _(Qci.lreach_sub _ _ _ _ L)Here)as In.
pose proof(proj1(forallb_forall _ _)All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfv,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(YMG _ _ _(set_locals ls(dec_clock x))_ _ M G B Cx Rest eq_refl).
- pose proof(Yeq _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(YaT _ _ Outside _(set_locals ls(dec_clock x))_ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.

Import QbMN Qai Qab QG.
Import SourceSemantics Parameters.

Definition Yfwp {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
forall site x args ls rt,
lreach(Yh guestFn_op_sload)h site x ->
YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args Yfv ls rt ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) /\
exists ws item,Ya9 start ws/\Yfab ws item bs/\
YfaT ws item(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.

Theorem Yfwq {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped h ->Yaj bs tx ->
Yfwp start h bs pl rows n bo arr tx log builder msg fence first ->
Yfwk start h.
Proof.
intros M Order Get y At.
destruct(Yfwo h y(proj1 M)At)as(site&x&args&ls&rt&L&Call&En&Inside).
destruct(Get site x args ls rt L Call En)as(Sk&ws&item&Work&Key&Layout).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as Mx.
destruct(Yfad(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first
Yco[Var Local(strlit "addr");Var Local(strlit "key")]Mx Key Layout Sk Order Inside(conj eq_refl eq_refl))
as(hp&Heap&_&Limit&_&Cache).
exists hp,ws,item;exact(conj Heap(conj Limit(conj Work Cache))).
Qed.

Theorem Yfwr input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->
reached main sys(Yh guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
Yaj bs tx ->Yfwp start h bs pl rows n bo arr tx log builder msg fence first ->
YfwV h lower.
Proof.
intros D start main M Sys At Time U P Order Get.
exact(Yfwl input ctxt s0 k sys h lower D M Sys At Time U P
(Yfwq start h bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))Order Get)).
Qed.
End QbMQ.

Module Q9L.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import Qeb QPD QaB Qcw Qar QT QU Qan Qaj QUm Qg6 QlK QQ QbT Q9Q QsN QnT QMe QwZ Q47 QR1 QVn Qab Qai QiL QJ Qcd Qgr Qac Qaa Qbj QaI QaR QMy QG QaQ Qad Qbp Qxe.
Open Scope N_scope.



 
Section AccountWatch.
Variable base:word 64.
Theorem Yfws {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
YeS s bs key ->Ya s(strlit "addr")key ->
YGj root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycl s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(Yg7 s t _ _ _ _ _ _ Frame TablesO)(frozen_frame owns base s0 s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycl s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(Yg7 s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(frozen_frame owns base s0 s mark Entry Fz)as Fm.
assert(Tz:RM marked/\RO marked).
{ destruct(Yif s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(Y7g mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf5q mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(YdcL mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(Yf5r mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(frozen_owned owns base s0 mark marked(YfZz mark marked bs tx msg fence first owns value TmO Mm Write)Fm)as Fz2.
destruct Tz as(Tz&TzO).
pose proof(Ycl marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(Yg7 marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(frozen_frame owns base s0 marked before Next Fz2)))Read)as(Wd&WdO&WdF).
exact(conj(Ycl done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(Yg7 done_ t _ _ _ _ _ _ Exit WdO)(frozen_frame owns base s0 done_ t Exit WdF))).
Qed.

Local Definition optional_tail_t:=YmO(Yh guestFn_get_account_optional).
Theorem Yfwt {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
YGj root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdX 8 "addr")optional_tail_t s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf5h true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(frozen_owned owns base s0 s u(YfZy s u bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key TablesO(or_introl eq_refl)Ms Addr Mark)Fz)as Fu.
pose proof(YZs s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycl u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(Yg7 u t _ _ _ _ _ _ Same RuO)(frozen_frame owns base s0 u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycl u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(Yg7 u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(frozen_frame owns base s0 u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf5h false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(frozen_owned owns base s0 mark marked(YfZy mark marked bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key RmO(or_introl eq_refl)Mm AddrM MarkM)Fm)as Fmk.
pose proof(YZs mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yif u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(Yfws root start marked last s0 key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ
(YDr mark marked key AddrM MarkM)Witness Read)as(Lm&Lo&Lf).
exact(conj(Ycl last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(Yg7 last t _ _ _ _ _ _ Exit Lo)(frozen_frame owns base s0 last t Exit Lf))).
Qed.

Lemma Yfwu {F}(u:state 64 F)bs tx msg fence first owns hp a:
Y7 u bs tx msg fence first owns ->Yo u hp ->tracked owns base a ->w2n a+8<=w2n hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Hp(_&b&len&O&C1&C2).
unfold Yo in H,Hp;rewrite Hp in H;injection H as ->.
destruct(Bounds b len O)as(_&_&E);lia.
Qed.

 
Lemma Yfwv input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)s ->
Ya9 start base ->owns base 40 ->
w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
YGj(Yh guestFn_get_account)s
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns/\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf5x input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Ykc input ctxt initial k sys after_block_read en D Sys
(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.

pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(h&os&fs&ws&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Hh,H;rewrite H in Hh;injection Hh as<-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Front NibNow Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
intros a T;rewrite(Keep a(proj1 T)(Yfwu en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.

 


End AccountWatch.
End Q9L.

Module Ql7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QZ5 QcM Qjg QY QT Qah QU Qax QQ QgD QR1 QaR QN Qaq Qas Qm1 QaQ QuD Qad Qa5 Qcp Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import alignment.



Definition Ymo ws item bs pl rows n bo arr tx log builder fence first b len:=
YS bs pl rows n bo arr tx log builder fence first b len \/YnP ws item b len.

Lemma YEF {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Y7 s bs tx msg fence first
(Ymo ws item bs pl rows n bo arr tx log builder fence first).
Proof.
intros((h&Ptr&_&_&Low&C) &_&_&hp&old&fresh&warm&
(H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds) &Sep).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,old,fresh,warm.
refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros q I;destruct(Items q I)as(R&A);split;[exact R|].
intros b len c k[Old|New]Seg;[exact(A _ _ _ _ Old Seg)|exact(Sep q I _ _ _ _ New Seg)].
- intros b len[Old|New];[exact(Bounds b len Old)|exact(YkU s hp ws item Low C b len New)].
Qed.

Lemma YO2 {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
YaC s ws item ->Yfab ws item bs ->
(forall b len,YnP ws item b len ->YU b len kb 32) ->
Y7 s bs tx msg fence first
(Ymo ws item bs pl rows n bo arr tx log builder fence first) ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros L A K(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&
Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds).
refine(conj L(conj A(conj K _)));exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
+intros q I;destruct(Items q I)as(R&Apart);split;[exact R|].
intros b len c k Old Seg;exact(Apart _ _ _ _(or_introl Old)Seg).
+intros b len Old;exact(Bounds b len(or_introl Old)).
- intros q I b len c k New Seg;exact(proj2(Items q I)_ _ _ _(or_intror New)Seg).
Qed.

Local Example setter_ws:keeps_key(strlit "ws")Ynj(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yfww {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YJF(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field Row H Al Lim Sup M T K V Run.
pose proof(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf5c s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret
Tables BsR TxR MsgR Member Field Row H Al Lim Sup M T K V Run)
as(stop&target&Ptr& (Grow&Cap) &_&_&_&Post&Keep).
destruct P as((h&Old&_&_&Low&C) &A&Gap&_).
refine(YO2 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yo in Old,H;rewrite H in Old;injection Old as<-.
destruct Post as(h' &_&_&_&Hp&Align&_).
unfold Yo in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yis s t hp stop ws item C Grow _ D B _).
- exact(Yap _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
End Ql7.

Module QbMR.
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
Import Qjl Q9L Qir Ql7 QcM Qjg Qar QT Qah QU Qan QSs Qaj QQ QsN QnT QwZ Q47 QR1 Qab Qai Qmt Qaf QJ Qcd Qgr Qaa Qbj QaI QaR QN QG Qad Qbp Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Lemma tracked_account(base:word 64)input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
reached QG.entry_call start root scope ->
reached root scope(Yh guestFn_get_account)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
YGj root scope(fun u=>RM u/\RO u/\frozen owns base s u) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YLL input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycl u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(Yg7 u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(Yti u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(Yfwu base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A&B&C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yif s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yfwt base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.

Theorem Yfwx input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ya9 start ws ->w2n YG<=w2n bs ->
forall key,account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(Yfwv ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
refine(YO2 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(Yfa2 s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yis s t hp stop ws item C Grow _ Dom B _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtL s hp item Ready b len Seg);lia.
Qed.
End QbMR.

Module QZ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiV Qeo QcM Qjg Qar Qe2 Qa3 Qap Qbq Qd5 QQ Qbm QeF Qab Qcg QJ Qag QN Qaq Qas QdB QEo Qad Qae.
Open Scope N_scope.
Local Opaque evaluate.


Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y2M=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yfwy {F} stmt(s t:state 64 F)fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->YaW r ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(Yup stmt s P Transport _(YoW stmt s P Transport YcH _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(Ybx _ 7 f((proj1(forallb_forall _ _))stack_ws f(YA3 f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Kx).
Qed.

Section Cache.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma YxQ(s t:state 64 F):
(forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->C s ->C t.
Proof.
intros Keys Ws D B Keep((h&H&A&Cap&Low&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
assert(Ptr:forall p,Yo s p ->Yo t p)by(intros p P;unfold Yo;rewrite Keys;[exact P|cbn;tauto]).
split.
- exists h;refine(conj(Ptr h H)(conj A(conj Cap(conj Low _)))).
refine(Yis s t h h ws item R(N.le_refl _)Ws D B _).
intros c len q Seg Fit;apply Keep.
pose proof(YkU s h ws item Low R c len Seg)as(_&_&End).
change(w2n Yz)with scratchStart in Cap;unfold YB in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Max&_).
refine(YqN s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout(Ptr hp P)Al(conj(N.le_refl _)Max)_ _ D B _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros q Cell;apply Keep.
exact(N.le_trans _ _ _(Ys0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout q Cell)Max).
Qed.

Lemma Yfwz stmt(s t:state 64 F)ev rec fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->
Ya3 s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->C s ->C t.
Proof.
intros Check M Fr St Run Flow.
destruct(Ys5 stmt s t ev rec fuel r Check M Fr St Run Flow)as(_&Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YxQ s t _(Yfwy stmt s t fuel r Check M Run Flow)D B Keep).
intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Cache.
End QZ6.

Module QGb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbEq QbMR QZ6 Qjg QY QT Qke Qan Qaj Qn5 QgL QaU QqH QdH QdX Qyr QQ Qa8 QbP Qfv Qab Qai QJ QaV Qcd Qac Qaa QN QkE QbEs QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.


Lemma YcK {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
Yl y=Yl x ->
YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbF y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq Live.
refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ _ _ _ Live).
- intros k _;rewrite(f_equal(@globals 64 _)Eq:globals y=globals x);reflexivity.
- rewrite(f_equal(@globals 64 _)Eq:globals y=globals x);reflexivity.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- intros a _;rewrite(f_equal(@memory 64 _)Eq:memory y=memory x);reflexivity.
Qed.

Theorem Yfx0 input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n Yz<=w2n target/\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->Yd5 en bs tx target) ->
Ya9 start ws ->
let P:=fun s=>YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ rj_inv h ev rec tail l bs tx msg fence first s/\
Yet s bs pl rows n bo arr tx log builder msg fence first/\
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(Yfav body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cc&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
exact(conj(Yji x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(YjU x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(Yil x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Cc&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yfwz ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
exact(conj(Ytc x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(YqG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(proj2(Ysc stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Cc&J&Ix&L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeV en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yd5 en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(YdfM en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(YfZ en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split;[exact(Yfwx input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc)|].
split.
+exact(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+exact(Yfas input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QGb.

Module QbMS.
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
Import QDI Qar QT Qah QU QeZ QBo Qf4 QrP QaJ Qap QaC QaU QkU QQ QbP Qbm QaE Qcg QJ Qac Qag Qoy Qiu QN Qas QGL QdB Qat Qad QbR.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Definition YSY {F}(x y:state 64 F):Prop:=
Yl y=Yl x \/
(mapped x/\memaddrs y=memaddrs x/\be y=be x/\
(forall k,List.In k Yiy ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
FLOOKUP(globals y)(Yag true)=FLOOKUP(globals x)(Yag true)).
Section RowsDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N)(items:list table_instance).
Local Abbreviation P:= (fun x:state 64 F=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma Yfx1(s t:state 64 F)stmt r:
P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yww s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Live _ Journal Before After).
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem Yfx2(Q:state 64 F->Prop)
(Keep:forall x y,YSY x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y)
(s t:state 64 F)(op:word 64)ev rec:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->P z/\Q z/\Ya3 z ev rec) ->
evaluate(YA,s)=(None,t) ->P t/\Q t/\Ya3 t ev rec.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(L&Qz&St).
split;[|exact(conj(Keep z(set_locals(locals s)z) (or_introl eq_refl) (fun _ _=>eq_refl)Qz)(YhZ z(set_locals(locals s)z)ev rec eq_refl St))].
exact(YcN z(set_locals(locals s)z)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L&Qz&Ez&Cz&Bz&Sz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Words).
split.
2:{ split.
- refine(Keep z t _ _ Qz).
+right;destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(conj Mz(conj(eq_trans(f_equal(@memaddrs 64 _)End)D)(conj(eq_trans(f_equal(@be 64 _)End)B)_))).
rewrite(f_equal(@globals 64 _)End:globals t=globals u);split;[exact Keys|].
set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(Yag true)allow _(Ymy,entry)(proj1 Mz)_ _ _ Body);vm_compute;reflexivity.
+intros a LowA;rewrite(f_equal(@memory 64 _)End:memory t=memory u);apply Words;lia.
- exact(YhZ u t ev rec(f_equal(@Yy _)End)
(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)). }
apply(YcN u t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After End).
apply(Yfx1 entry u Ymy _(YcN z entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L)Body).
+intros key In;apply Keys;apply in_or_app;now left.
+intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Ymy,entry)(proj1 Mz)_ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros a E;apply Words;lia.
Qed.
End RowsDispatch.

Lemma Y7P {F} (Q:state 64 F->Prop)
(Keep:forall x y,YSY x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y)main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
List.In op YAT ->reached main start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
let P:=fun z:state 64 F=>Ybw z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(forall h y r,reached main start(Yh(YtW op))h ->
Yl h=Yl a ->evaluate(Yh(YtW op),h)=(r,y) ->Yaf r ->
P y/\Q y/\Ya3 y ev rec) ->
evaluate(YA,a)=(None,out) ->P out/\Q out/\Ya3 out ev rec.
Proof.
intros Byte Site Fetch M Fe Gap Low Before After P Body Call.
apply(Yfx2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Q Keep a out _ ev rec Fetch M Fe Low Gap);[|exact Call].
set(en_d:=Ya0 a(n2w op)).
pose proof(YiO main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->P x/\Q x/\Ya3 x ev rec ->P y/\Q y/\Ya3 y ev rec).
{ intros x y SF(I&Qx&St);split;[exact(YcN x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After SF I)|].
split;[refine(Keep x y(or_introl SF)_ Qx);intros;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);reflexivity|].
exact(YhZ x y ev rec(f_equal(@Yy _)SF)St). }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main start en_d z op _ _ ret(YFI op Byte)(YFH op Byte)(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main start en_d z op _ _ exn(YFI op Byte)(YFH op Byte)(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
Qed.

Lemma Yfx3 {F} main(start a out:state 64 F)root stack ev rec tail op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
List.In op YAT ->reached main start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
let P:=fun z:state 64 F=>Ybw z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(forall h y r,reached main start(Yh(YtW op))h ->
Yl h=Yl a ->evaluate(Yh(YtW op),h)=(r,y) ->Yaf r ->
P y/\Ya3 y ev rec) ->
evaluate(YA,a)=(None,out) ->P out.
Proof.
intros Byte Site Fetch M N Low Before After.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
intros P Body Call.
refine(proj1(Y7P(fun _=>True) (fun _ _ _ _ I=>I)main start a out ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte Site Fetch M Fe Gap Low Before After _ Call)).
intros h y r Hit Eq Run Good;destruct(Body h y r Hit Eq Run Good)as(R&St);exact(conj R(conj Logic.I St)).
Qed.
End QbMS.

Module QbMT.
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

Import QY QT QU QcN Qadg Q2O Qadf QWb Qaib Qade QoX QXI QQ QV3 QW9 QsT Qaih QVm Qfi QaI QN QfB Qas Qad Qa5 Qcp Qae Qaij Qaic Qte.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Lemma Yfx4 {F}(s:state 64 F)tab nodes next live slots:
Yj s tab 72=Word(n2w 0) ->Yu9 s tab nodes next live slots ->slots=[].
Proof.
intros Zero((_&Cell) &_&Valid&_).
destruct slots as[|a rest];[reflexivity|].
change(Yj s tab 72=Word a)in Cell;rewrite Zero in Cell;injection Cell as<-.
inversion Valid as[|? ? ((Lo&_) &_)_];change(0<0)in Lo;lia.
Qed.

Lemma Yfx5 {F}(s:state 64 F)hp r:
Ybe s hp r ->Yj s(Yx r)72=Word(n2w 0) ->
YaB s hp r.
Proof.
intros(Base&W&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&
Lay&Head&Pool&Bal&Bound&Idx&Shape)Zero.
rewrite(Yfx4 _ _ _ _ _ _ Zero Pool)in Head,Bal.
refine(conj Base(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj End _)))))))).
destruct Shape as[(-> &Empty&_)|(Pos&root&tag&Route)].
- change(w2n next=1)in Bal.
assert(E:next=n2w 1)by(rewrite<-(n2w_w2n next);now rewrite Bal).
subst next;left;auto.
- right;exists pos,next;split.
+split;[exact(conj Lay Head)|exists root,live,tag;auto].
+split;[exact Bound|].
unfold Ytz in Bal;rewrite(proj2(N.eqb_neq(w2n pos)0)ltac:(lia))in Bal.
change(w2n next=2*w2n pos+0)in Bal;lia.
Qed.

Lemma Yfx6 {F}(s:state 64 F)hp r:
YaB s hp r ->YCB s r ->
Yd6 s(Yx r) \/Ydbx s r.
Proof.
intros(_&_&_&C)[E|(pos&next&live&tag&slots&root&Pos&Row)];[now left|right].
pose proof Row as(_&_&Pool&_).
rewrite(Yfx4 _ _ _ _ _ _(YcTb _ _ _ _ _ _ C)Pool)in Row.
exists pos,next,live,tag,root;auto.
Qed.




 
Theorem Yfx7 {F}(s t:state 64 F)hp r key value ret:
YaB s hp r ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YII hp r key ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yj t(Yx r)72=Word(n2w 0).
Proof.
intros Fresh(Ready&Linked)Hp Al Lim Query M T K V Run.
destruct(Yfx6 s hp r Fresh Linked)as[Empty|Front].
- destruct(Yd5z s t r hp value ret(proj2(proj2(proj2 Fresh)))Empty M T V Run)
as(_&_&_&Pool&_).
exact(proj2(proj1 Pool)).
- destruct(Ydc9 s t hp r key value ret Ready Front Hp Al Lim Query M T K V Run)
as[(_&pos&next&live&tag&root&_&_&_&Pool&_)|
(nodes&order&stop&_&_&_&pos&next&live&tag&root&_&_&_&Pool&_)];
exact(proj2(proj1 Pool)).
Qed.

Theorem Yfx8 {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YaB s hp r ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
w2n Yz<=w2n key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yj t tab 72=Word(n2w 0).
Proof.
intros a tab size Fresh(Ready&Shape)Heap Al Lim High KeyFit M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
assert(Q:YdG2 tab hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(Qas.table_stride r)key size).
{ split;[right;auto|apply(YdFz tab(array_keys a) (array_nodes a) (array_order a) (YcZ a) (Qas.table_stride r)key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
assert(Sep:YzG tab(array_order a)(YcZ a)key size)by(left;unfold YbYx;exact(N.le_trans _ _ _ End0(N.le_trans _ _ _ Lim High))).
destruct(Yfx6 s hp r Fresh Shape)as[Empty|(pos&frontier&live&tag&root&Pos&Row)].
{ destruct(Yd5z s t r hp value ret(proj2(proj2(proj2 Fresh)))Empty M T V Run)
as(_&_&_&Pool&_).
exact(proj2(proj1 Pool)). }
set(cap:=YcZ a).
destruct(classical_dec(w2n frontier=cap))as[AtCap|Spare].
- destruct Ready as(Base&Width&Wide&Min&Ak&An&Ao&End&Rep).
pose proof(Yd66 s r pos frontier live tag root Row)as Rdy.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold Ytz in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,YcZ,a;lia).
destruct(YdG7 s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)(table_lanes r)cap frontier value key ret Rdy(proj1 Nx)AtCap Room Heap Lim KBase Ak An Ao Al End eq_refl Cap Q M T V K Width Run)
as[Same|(ns&ord&New&_)].
+exact(proj2(proj2(proj1 Same)72 _(or_introl eq_refl))).
+exact(proj2(proj2(proj1 New)72 _(or_introl eq_refl))).
- pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6b frontier[]cap).
{ intros _;unfold Ytz in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,YcZ in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd6i s t r pos frontier live tag[]root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+exact(proj2(proj1(proj1(proj2(proj2 Old))))).
+exact(proj2(proj1(proj1(proj2(proj2 New))))).
Qed.
End QbMT.

Module QbMU.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdf Qb2 QbMT Qb8Z QkI Qhv QY QT QU QdV Qaw8 QQ Q9I QdA Qb9 QaI Qaq Qas Qad Qa5 Qcp Qae.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).

Definition mark_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,Yo s hp/\Yx r=dst/\YaP s hp r/\YX2 hp r key.
Lemma Yfx9 {F}(s:state 64 F)dst key hp r:
mark_key s dst key ->Yo s hp ->Yx r=dst ->Ybe s hp r ->
YaP s hp r/\YX2 hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Ya7 s h hp q r(proj1 R)I);congruence).
unfold Yo in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.
Lemma YfxA {F}(s t:state 64 F)hp r key value ret:
YaB s hp r ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YX2 hp r key ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
Yj t(Yx r)72=Word(n2w 0).
Proof.
intros Fresh Row H Al Lim[(Hi&Fit)|Q]M T K V Run.
- exact(Yfx8 s t hp r key(Word value)ret Fresh Row H Al Lim Hi Fit M T K V Run).
- exact(Yfx7 s t hp r key(Word value)ret Fresh Row H Al Lim Q M T K V Run).
Qed.

 
Definition YfxB {F}(s:state 64 F)hp owns r key:Prop:=
(YaP s hp r/\YX2 hp r key) \/
(YaB s hp r/\Yb5(Yau r)owns key).

Definition YfxC {F}(s:state 64 F)owns dst key:Prop:=
forall hp r,Yo s hp ->Yx r=dst ->Ybe s hp r ->
YfxB s hp owns r key.

Lemma YfxD {F}(s:state 64 F)owns dst key:
mark_key s dst key ->YfxC s owns dst key.
Proof. intros Mk h r H T R;left;exact(Yfx9 s dst key h r Mk H T R). Qed.

Lemma YfxE {F}(s:state 64 F)hp(small large:word 64->N->Prop)r key:
(forall b n,small b n ->large b n) ->YfxB s hp small r key ->YfxB s hp large r key.
Proof.
intros Inc[L|(Strong&Fit&Q)];[now left|right;split;[exact Strong|split;[exact Fit|]]].
intros x W;destruct(Q x W)as(b&n&O&C);exists b,n;auto.
Qed.

Theorem YfxF {F}(s t:state 64 F)hp owns r rows key value ret:
YfxB s hp owns r key ->YcY s hp owns(r::rows) ->(forall q,List.In q rows ->Yx r<>Yx q) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
(YdA r new=r \/w2n hp<=w2n(array_keys new)) /\YcY t stop owns(YdA r new::rows) /\
forall b n a,YmT owns rows b n ->YB b n a ->memory t a=memory s a.
Proof.
intros[ (R&J) | (R&Fit&Owned) ]G Ne Bounds H A Max M T K V Run.
- destruct(Yf3j s t hp owns r rows key value ret R G Ne Bounds J H A Max M T K V Run)
as(stop&new&P&Al&Span&Origin&_&Gr&Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
- assert(Q:forall x,Ycy key(Yau r)x ->exists b n,YmT owns rows b n/\YB b n x).
{ intros x W;destruct(Owned x W)as(b&n&O&C);exists b,n;exact(conj(or_introl O)C). }
destruct(YeI4 s t hp owns r rows key value ret R G Ne Bounds Q Fit H A Max M T K V Run)
as(stop&new&P&Al&Span&Origin&_&Gr&Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
Qed.

Theorem YfxG {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
YfxB s hp owns dst key ->(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
YcM s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->
YaB s hp dst ->YcY s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Yt2 segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yv2 segments hp top in
Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YcM t top directory more records zones/\Yo4 hp segments records zones more records zones/\
YaB t top(YdA dst arrays) /\YcY t top owns(YdA dst arrays::rows) /\
(forall r,List.In r(YdA dst arrays::rows) ->Yt2 more records zones r) /\
(forall b len a,Yeo s hp directory segments records zones b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,YmT owns rows b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M T K V[(R&J)|(_&Fit&Owned)]Ne Bounds Dir Al Limit Strong G Sep Run.
- destruct(Yf3k s t hp owns dst rows key value directory segments records zones rv M T K V J Ne Bounds Dir Al Limit R G Sep Run)
as(top&arrays&P&A&Span&_&Final&Growth&New&Gr&Away&Words&Keep).
exists top,arrays;split;[exact P|split;[exact A|split;[exact Span|split;[exact Final|split;[exact Growth|]]]]].
split;[|exact(conj Gr(conj Away(conj Words Keep)))].
exact(Yfx5 t top _(proj1 New)(YfxA s t hp dst key value rv Strong R(proj1 Dir)Al Limit J M T K V Run)).
- refine(Yer2 s t hp owns dst rows key value directory segments records zones rv M T K V _ Fit Ne Bounds Dir Al Limit Strong G Sep Run).
intros x W;destruct(Owned x W)as(b&n&O&C);exists b,n;exact(conj(or_introl O)C).
Qed.
End QbMU.

Module QbMV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbd QY QT Qbb Qas QaQ Qbt QaW.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).

 
Definition YfxH {F}(s:state 64 F)bs tx dst:Prop:=
Yj s bs 72=Word dst \/
exists spec,List.In spec tx_rows/\List.In(record_offset spec)[8;24;40;56] /\
Yj s tx(record_offset spec)=Word dst.

Lemma YfxI {F}(s:state 64 F)bs tx dst old fresh:
List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YfxH s bs tx dst ->
exists front item post,old++fresh=front++item::post/\Yx item=dst/\
(List.In item old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx item)) /\
forall a,exists old' fresh',old'++fresh'=front++YdA item a::post/\
(forall t:state 64 F,
List.Forall2(YaR t bs)(block_rows++[YaF])old ->
List.Forall2(YaR t tx)tx_rows fresh ->
List.Forall2(YaR t bs)(block_rows++[YaF])old' /\
List.Forall2(YaR t tx)tx_rows fresh') /\
(forall r,List.In r old' ->r=YdA item a \/List.In r old).
Proof.
intros Block Tx[D|(spec&Tin&Mut&D)].
- assert(I:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;now left).
destruct(Ybl s bs _ _ _ Block I)as(pre&item&rest&E& ((_&Slot) &_)).
change(Yj s bs 72=Word(Yx item))in Slot.
exists pre,item,(rest++fresh);split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+left;rewrite E;apply in_elt.
+intro a;exists(pre++YdA item a::rest),fresh;split;[rewrite<-app_assoc;reflexivity|split].
*intros t B T;split;[apply YTY;now rewrite<-E|exact T].
*intros r J;apply in_app_or in J as[J|[<-|J]];[right;rewrite E;apply in_or_app;now left|now left|].
right;rewrite E;apply in_or_app;right;now right.
- destruct(Ybl s tx _ _ spec Tx Tin)as(pre&item&rest&E& ((_&Slot) &_)).
exists(old++pre),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+right;exists(record_offset spec);auto.
+intro a;exists old,(pre++YdA item a::rest);split;[rewrite<-app_assoc;reflexivity|split].
*intros t B T;split;[exact B|apply YTY;now rewrite<-E].
*auto.
Qed.
End QbMV.

Module QbMW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QbMT Qb8Z Qbd QRS QcF QY QT QU QQ QwK Qbb Qb9 Qn6 QaI QaR Qaq Qas QfZ QaQ Qad Qbt QaW Qcp Qae QbMV QbMU.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem YfxJ {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->Y7 s bs tx msg fence first owns ->
YfxH s bs tx dst ->YfxC s owns dst key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybe s h r) ->
forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
Slot Supported ArgD Key Val Run.
destruct(YfxI s bs tx dst old fresh Block Tx Slot)as(front&target&post&Rows&Di&_&Replace).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence)Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->Yx target<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx front)(map Yx tail)(Yx target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YAR s hp owns _(target::front++tail)
(fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(YfxF s t hp owns target(front++tail)key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence)Key Val Run)
as(top&arrays&P&Al&Span&Origin&Members&Keep).
pose proof(YAR t top owns _ _(fun r=>proj1(middle_members front tail(YdA target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yhp s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YBU s t ret M Run)as Gl.
destruct(Replace arrays)as(os&fs&New&Bind&_).
exists top,os,fs,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
assert(B:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(TxB:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
destruct(Bind t B TxB)as[OldB FstB];split;[exact OldB|split;[exact FstB|]]. split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(os++fs)++warm=front++YdA target arrays::tail)by(unfold tail;rewrite New,<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbMW.

Module QbMX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QbMT Qb8Z QbMU QbMW Qb7x Qbd QRS QbR Qar QkI Qem QmQ QYV QcF QY QT Qa3 QU QbG QZ Qcl QQ QwK Qbb Qbs Qb9 Qn6 QaI Qaq Qas QfZ QaQ Qad Qa5 Qbt QaW Qcj QbMV.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem YfxK {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->YC1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
YfxH s bs tx dst ->YfxC s owns dst key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YC1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YfxJ s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Reads).
assert(hs=hp)by(unfold Yo in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder&SApart&SBuf).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhp s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhp s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len \/YZ st b len).
assert(WithIndex:YcY s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L&W&Wide&Live);exact(Yha _ _ _ _ _ _ Live L Wide b len Part). }
destruct(YfxI s bs tx dst old fresh Block Tx Slot)as(front&item&post&ListEq&Di&WhichItem&Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(YfxE s hp owns extended item key(fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence)RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx front)(map Yx post)(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YfxG s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit(Strong item Item WhichItem)
(YAR s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yv2 parts hp top)in*.
set(new:=YdA item arrays)in*.
destruct(Replace arrays)as(oldNew&freshNew&NewList&Bind&FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YAR t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:YaB t top st).
{ destruct Rst as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st))).
{ rewrite(YbG(Yag true)_(Ybx _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya7 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=oldNew)by(apply(Yhp t hp' top bs _ _ _ B' BoN);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(Yhp t hp' top tx _ _ _ T' TxN);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
- exact(SApart b len p bytes(or_introl Prefix)Part).
- exact(SApart b len p bytes(or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold YU in*;tauto. }
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YBU s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(YYD s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,Ycw parts records zones b len ->Ycw more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**refine(YeFW s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YBU s t ret M Run(Yag false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
End QbMX.

Module QbMY.
Import Qb84 Qb83 Qb82 Qan.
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
Import Qeb QaA QvS Qb8Z QbMX QbMU QbMW Qqp Qar QY QT QU QbG QZ Qcl QaH QQ QmF QnT Qbs Qac QN Qaq Qas Qy6 QaQ QfP Qad Qee QaW Qcp QbMV Qno QsN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YfxL {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
YfxH s bs tx tab ->
YfxC s(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)Slot Target T K V Run.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(YfxK s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab key value ret owns
(fun b len O=>O)M Pair Slot Target T K V Run)as(After&Words).
pose proof(proj1 Pair)as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+split.
*apply(Yrj s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YB in*;lia].
*apply(YhD s t tx Fields).
intros q J;pose proof(Yf1d q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YB;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf28 head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.


Theorem YfxM {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
YfxH s bs tx tab ->
mark_key s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M Before Slot Mark.
exact(YfxL head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret M Before Slot(YfxD s _ tab key Mark)).
Qed.

Lemma YfxN {F}phase(s:state 64 F)tx key hp:
Yo s hp ->aligned 3 hp ->account_key_phase phase s tx key ->
exists tab,Yan s tx 8 tab/\mark_key s tab key.
Proof.
intros Hp Al[((h&r&H&Slot&R&W) &Hi&Fit)|(h&r&H&Slot&R&W&Q)];
exists(Yx r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold Yo in Hp,H;rewrite Hp in H;injection H as<-.
exact(Yf3i phase s hp r key R Al Q).
Qed.

Theorem YfxO {F}phase(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first name key:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->account_key_phase phase s tx key ->Ya s(strlit name)key ->
evaluate(YdX 8 name,s)=(None,t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
destruct(YfxN phase s tx key hp H A Ready)as(tab&Slot&Target).
destruct(Yk9 s t 8 name tx tab key(proj1 M)Ts Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 8=Word tab)by(change(Yj(Yl en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(Yh3 s en h r Entry Row)Q)). }
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfxM head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key(n2w 1)ret Me Pre(or_intror(ex_intro _(Build_record_table 8 20 24 32)(conj(or_introl eq_refl)(conj(or_introl eq_refl)SlotE))))TargetE T Key V Body).
Qed.

Lemma YfxP {F}(s:state 64 F)bs key hp:
Yo s hp ->aligned 3 hp ->YeS s bs key ->
exists tab,Yan s bs 72 tab/\mark_key s tab key.
Proof.
intros Hp Al[((h&r&H&Slot&R&W) &Hi&Fit)|(h&r&H&Slot&R&W&Q)];
exists(Yx r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold Yo in Hp,H;rewrite Hp in H;injection H as<-.
exact(Yf3i true s hp r key R Al Q).
Qed.

Theorem YfxQ {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key result:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&Bs&_).
destruct(YfxP s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YoQ s t bs tab result(proj1 M)Bs Slot Run)
as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(Yh3 s en h r Entry Row)Q)). }
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfxM head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key(n2w 1)ret Me Pre(or_introl SlotE)TargetE T Key V Body).
Qed.
End QbMY.

Module QbMZ.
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
Import Qeb QvS Qb8Z QbMU QbMW Qqp QbMY QY QU Qr2 QQ Qac QN Qas QaQ Qad Qcp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YfxR {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YfO s tx key ->Ya s(strlit "k")key ->
evaluate(YdX 40 "k",s)=(None,t) ->G t.
Proof.
intros G M Before(h&item&P&Slot&Tr&Width&Bound)K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
assert(h=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst h.
set(tab:=Yx item)in*.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(Yf3i true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(Yk9 s t 40 "k" tx tab key(proj1 M)Ts Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 40=Word tab)by(change(Yj(Yl en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&Ptr&R&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(Yh3 s en h r Entry Row)Q)). }
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfxM head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key(n2w 1)ret Me Pre(or_intror(ex_intro _(Build_record_table 40 52 56 8)(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj(or_intror(or_intror(or_introl eq_refl)))SlotE))))TargetE T Key V Body).
Qed.
End QbMZ.

Module QbMa.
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
Import Qeb QaA Qb8x Qb8m Qar QY QT QU QrX QZ QQ QnT Qgr Qac QaI QN Qaq QaQ Qad Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(YS bs pl rows n bo arr tx log builder fence first).

Definition YfxS(s t:state 64 F):Prop:=
RM t/\memaddrs t=memaddrs s/\be t=be s/\
(forall off,List.In off[16;32;48;64] ->Yj t tx off=Yj s tx off) /\
forall hp,Yo s hp ->Yf4L s t tx hp.

Lemma YfxT(s u t:state 64 F):YfxS s u ->YfxS u t ->YfxS s t.
Proof.
intros(R&D&B&Slots&P)(T&Dt&Bt&St&Q).
refine(conj T(conj(eq_trans Dt D)(conj(eq_trans Bt B)(conj(fun i I=>eq_trans(St i I)(Slots i I))_)))).
pose proof R as(h&_&_&_&H&_).
intros hp Ptr;exact(Yf5C s u t bs pl rows n bo arr tx log builder msg fence first hp h(P hp Ptr)D B Slots R H(Q h H)).
Qed.

Lemma YfxU(s t:state 64 F):RM s ->Yl t=Yl s ->YfxS s t.
Proof.
intros R E.
refine(conj(Ycl s t _ _ _ _ _ _ _ _ _ _ _ _ E R)
(conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(conj _ _)))).
- intros i _;exact(f_equal(fun x=>Yj x tx i)E).
- intros hp _ off r _ _ _ b len a _ _;exact(f_equal(fun x=>memory x a)E).
Qed.

Lemma YfxV(s t:state 64 F):RM s ->RM t ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YB tx 72 a ->memory t a=memory s a) ->
(forall hp,Yo s hp ->Yf4L s t tx hp) ->YfxS s t.
Proof.
intros(h&_&_&_&_&_&_&_&F0&F1&F2&F3&_)R D B Keep Step.
refine(conj R(conj D(conj B(conj _ Step)))).
pose proof(w2n_lt h);intros i I;unfold Yj;apply Keep;unfold YB.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
Qed.

Lemma YfxW(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YfxS s t.
Proof.
intros R T H D B Keep.
apply(YfxV s t R T D B).
- destruct R as(q&_&_&_&P&_&_&A&C&E&G&J&_).
pose proof(Yc0 s hp q H P)as Eq;subst q.
intros a L;unfold YB in L;apply Keep;lia.
- intros q P;pose proof(Yc0 s hp q H P)as Eq;subst q.
exact(Yf5D s t bs pl rows n bo arr tx log builder msg fence first hp R H Keep).
Qed.

Lemma YfxX phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->
YfxS s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T&K).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[apply(YfxV s t R T D B)|exact K].
- intro addr;exact(YfZy s t bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key R
(or_introl eq_refl)M A Run tx 72 addr(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(Yf59 s t bs tx msg fence first owns hp(Build_record_table 8 20 24 32)"addr" key R
(or_introl eq_refl)M A Run(or_introl eq_refl)).
Qed.

Lemma YfxY(s t:state 64 F)ret:
RM s ->RM t ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YfxS s t.
Proof.
intros R T M Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YfxV s t R T D B).
- intro addr;exact(YfZz s t bs tx msg fence first owns ret R M Run tx 72 addr
(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(Yf5A s t bs tx msg fence first owns hp ret R M Run).
Qed.
End Effects.
End QbMa.

Module QbMb.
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
Import Qeb QaB QvS QbMa Qqp QbMY Qcw Qar QT QU QQ QsN QnT QMe Q47 Qab QiL QJ Qac QaI QaR QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variables buf cell dir msg fence first:word 64.
Variable floor:N.
Variables packet stop:word 64.
Variable head:state 64 F.
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Move:=Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let RM:=fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first.
Lemma YjV(s:state 64 F):G s ->RM s.
Proof.
intros A;exact(Yp3 s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 A))).
Qed.

Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->G en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->G t.

Lemma YfxZ(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->G s ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Entry Tables)as Start.
pose proof(YfxQ head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key value
Mm Start(Yif s mark bs key Entry Phase)Key Write)as W.
exact(Move done_ t Exit(Witness before done_ ret AtWitness(Move marked before Next W)Read)).
Qed.

Lemma Yfxa(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->G s ->
account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit State Phase Block Addr Run.
pose proof(YjV s State)as Tables.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmO(Yh guestFn_get_account_optional)).
destruct(YaD(YdX 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YfxX bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
pose proof(YfxO true head s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Ms State Phase Addr Mark)as Gu.
pose proof(proj1 A)as Ru.
pose proof(YZs s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Same Gu).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Entry Gu)as B.
pose proof(YjV mark B)as Rm.
pose proof(YfxO false head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Mm B(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))AddrM MarkM)as C.
pose proof(YZs mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yif u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YfxZ marked last key value AtBlock C BlockZ
(YDr mark marked key AddrM MarkM)Read)as D.
exact(Move last t Exit D).
Qed.
End Account.
End QbMb.

Module QbMc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QgG Qbg QaB QbMZ Qb8l QOu QbMb QvS Qqp QY QT QU Qbf QdI QZ Qbh QMt Qr2 QQ Qvw QcI QmF Qbc Qaw Qab QbD Qag Q5k Q0d QN Qaz Qee Qam Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.

Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let kb:=YE bs.

Lemma YXt(s t:state 64 F):
mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n kb)52 ->G t.
Proof.
intros M Before PL Lo Hi L O BA Low Glo D B W.
pose proof Before as(Pair& (Warm&Fields) &Early).
pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp&os&fs&ws&H&A&Max&BT&TF&FM&MF&FH&_).
split.
- refine(Yf4K s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 52
M Pair RM Low ltac:(lia)L ltac:(lia)ltac:(right;lia)_ Glo D B W).
exists kb,64;split;[left;apply active_key_region|lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Yrj s t msg ltac:(lia));[intros a[Start Limit];apply W;lia|exact Warm].
*apply(YhD s t tx Fields);intros spec I;pose proof(YCe spec I).
unfold Yj;apply W;rewrite Yq by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.

Lemma YNf(s t:state 64 F):mapped s ->Yle s t ->G s ->G t.
Proof.
intros M(Eq&D&B&W).
apply(Yu4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M D B);
[intros;now rewrite Eq|now rewrite Eq|exact W].
Qed.

Theorem Yfxb(s t:state 64 F)ret:
G s ->YfO s tx kb ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord kb) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Prefix Cache PL Lo Hi After O BA Low M Buf Run.
pose proof(proj1(proj1 Prefix))as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Floor:w2n kb+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YNf s t M _ Prefix).
exact(conj(f_equal snd Data)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:G en).
{ refine(YNf s en M _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before))))). }
assert(Ce:YfO en tx kb)by(apply(Yw8 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord kb))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord kb));rewrite Ge;exact Buf).
pose proof(YPP entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=kb)by(now injection Id).
destruct(Yjp entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YXt entry z Me(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en entry eq_refl Pre)PL Lo Hi After O BA Low Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfO entry tx kb)by(exact(Yw8 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbj entry z tx kb Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")kb)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfO u tx kb)by(exact(Yw8 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YfxR head u mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first kb Mu
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl Ck)Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(YNf mid t Mm _ Imid).
exact(conj(f_equal snd All)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst All))))).
Qed.
End Getter.
End QbMc.

Module QbMd.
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
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7.
Theorem Yfxc {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:
mapped s ->YEX s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp log ->
YEX t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)
Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(Own:reg log YJ)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcA s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YJ b len Own Seg);unfold YU in Far;apply Write;lia. }
assert(Parts:forall b len,Yeo s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(YuU s hp dir parts records zones floor Cat Floor b len Piece).
destruct(Ync s hp dir parts records zones Dir b len Piece)as(_&_&End);apply Write;lia. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Yda s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Ypj s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YkD s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeFW s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End QbMd.

Module QbMe.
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
Import QbA Qb7x Qbd QbR QcF QaC QgO QbMd QQ Qb9 Qb2w Qbj QaI Qaq Qas Qy6 Qad Qa5 Qbt QaW Qcj Qae.
Open Scope N_scope.

Import alignment.
Theorem Yfxd {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top:
mapped s ->YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->owns log YJ ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->
memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp log ->
YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt&Cat&P&h&st&H&Nx&Rst&Upper)Ptr Stop Al Span Before After IdxLo FloorLo Own BG TG Accounts Names Dom Byte Write.
split;[exact(YU4 s t bs tx msg fence first hp top owns log Rt Ptr Stop Al Span Before After Own BG TG Dom Byte Write)|].
destruct Rt as(h0&old&fresh&warm&H0&_&_&_&TxFit&FM&MF&FH&_&_&B&T&_&Gr&_).
pose proof(eq_trans(eq_sym Ptr)H0)as E0;injection E0 as<-.
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as<-.
split;[exact(Yfxc s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top M Cat Ptr Stop
(proj1 Span)ltac:(lia)Before After IdxLo FloorLo Accounts(Names false)Dom Byte Write)|].
assert(Ready:forall r,List.In r(old++fresh) ->Ybe s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
pose proof(proj1(P hp old fresh st Ptr B T Ready Nx Rst))as IxLow.
assert(RstV:YaB t top st).
{ destruct Rst as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Yda s hp st b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
split;[|exists top,st;rewrite Names;exact(conj Stop(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya7 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
pose proof(YkD s t hp top owns _ Gr(proj1 Span)Dom Byte)as Frame.
assert(Rv:forall r,List.In r(old++fresh) ->Ybe t top r).
{ assert(Keep:forall r b len a,List.In r((old++fresh)++warm) ->YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r b len a I Seg[L U];destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Far).
destruct(YcA s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YJ b len Own Seg);unfold YU in Far;apply Write;lia. }
intros r I;exact(proj1(proj1(Frame Keep)r(in_or_app _ _ _(or_introl I)))). }
assert(old'=old).
{ apply(Ysz t hp' top bs _ old' old B');[|intros r I;apply R';apply in_or_app;now left|intros r I;apply Rv;apply in_or_app;now left].
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(fresh'=fresh).
{ apply(Ysz t hp' top tx _ fresh' fresh T');[|intros r I;apply R';apply in_or_app;now right|intros r I;apply Rv;apply in_or_app;now right].
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
subst old' fresh';exact(P hp old fresh st Ptr B T Ready Nx Rst).
Qed.
End QbMe.

Module QbMf.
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
Import QaA Qb7x Qbd QbR Qar QY QT Qa3 QU Qb87 Qoe QbG Qcl QoX QQ QgD Qb86 Qbb Qbs Qb9 QOK Qb85 Qkk QlS Qfi QaI QB1 QN Qaq Qas Qy6 QaQ Qad Qa5 Qbt QaW Qcp Qcj.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yfxe {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:
let G:=YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
(exists h row,Yo s h/\Yx row=tab/\YaP s h row) ->
Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Tables&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Spec Mut Slot(hq&row&Hq&Erow&Trunc)Arg Run.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaR s tx spec r ->Ybe s hp r ->YCB s r).
{ intros _ hp r _((_&At) &_)Ready;rewrite Slot in At.
assert(r=row)by(apply(Ya7 s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(Yf2D s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).

destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Yvr s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Yvr s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybl s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yx r))by(congruence).
destruct(Yf2F s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence)ret M Dir Reads(Sep r I)I Name Ready Apart Live ArgR Run)
as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YYd t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd5u s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXt s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(Yly s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:YcY t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd4v s t hp reg(old++pre)r post Group Unique Dom Byte(YvG s t r hp ret Live(proj1 M)ArgR Run)New)). }

pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(Y3H s t bs _ old 80 Dom ltac:(lia)Yf1c);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(Y3H s t tx _ fresh 72 Dom ltac:(lia)Yf1d);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold Yo in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_&Protect&_).
assert(RstV:YaB t hp st).
{ destruct Rst as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp hp _ _ _(table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(YvG s t r hp ret Live(proj1 M)ArgR Run).
intros(c&k&Hit&Cont).
pose proof(Protect c k b len(or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold YU,YB in*;lia. }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st))).
{ rewrite(YbG(Yag true)_(Ybx _ 10)(Yh guestFn_htab_del)
ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Storage:Yj8 t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya7 t hp' hp ix st(YaQ t hp' ix I')(YaQ t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybe t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).

assert(Eo:old'=old).
{ refine(eq_sym(Ysz t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(Ysz t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }

split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+exact(Yf2E s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
+exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
Qed.
End QbMf.

Module QbMg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbMe Qb7x Qar QY QbG QLH QrX QZ QaC QgO QkU QQ Qbs QiH QajC QN Qaq Qas Qad QeP Qcp Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yfxf {F}(s en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top nj rn tab:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let G:=YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in
mapped s ->G s ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->
YtQ s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->Yj s tx 64=Word tab ->
globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->YQA s en hp top log ->
G en/\Yo en top/\Yj en tx 64=Word tab/\exists r,Yx r=tab/\YaP en top r.
Proof.
intros owns G M P H Al Span Before After IdxLo FloorLo O N Slot Ge De Be Jf.
pose proof(proj1 P)as(h&_&_&_&Ptr&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(Yc0 s hp h H Ptr)as Eq;subst h.
assert(Own:owns log YJ)by(left;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity).
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(Yfxd s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top
M P H Hen Al Span Before After IdxLo FloorLo Own _ _ _ _ De Be(fun a Bound=>Jf a(or_introl Bound))).
+apply Keys;discriminate.
+apply Keys;discriminate.
+apply Keys;discriminate.
+intros[];apply Keys;discriminate.
- split;[exact Hen|split].
+unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r&Sr&Tr&Far&_).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(YWL en hp top r);[|exact(proj1 Span)].
apply(Yep s en hp r Tr De Be).
intros b len a Seg C.
pose proof(YiI s hp r b len Tr Seg).
pose proof(Far log YJ b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YB,YU in*;lia.
Qed.
End QbMg.

Module QbMh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qb7x Qb8P QVS Qar QY QT QU QbG QZ Qcl QQ Qbs Qb9 QaxV QaR Qaq Qas Qaz QaQ Qad Qcp.
Open Scope N_scope.
Import alignment.

Local Abbreviation setter:= (Yh guestFn_htab_set).
Lemma Yfxg {F}(s:state 64 F)bs tx msg fence first owns tab hp r:
Y7 s bs tx msg fence first owns ->owns(YE bs)64 ->
Yj s tx 64=Word tab ->Yo s hp ->Yx r=tab ->YaP s hp r ->
undo_key s tab(YE bs).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_&Bounds)
Buf Slot H E Tr.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YDw _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yj s tx 64=Word(Yx q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(Ya7 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(Yau r=52)in Width.
exists hp,r;refine(conj H(conj E(conj Tr _))).
pose proof(proj2(proj2(Bounds _ _ Buf)))as End.
set(k:=YE bs)in*.
assert(Al:aligned 3 k)by(unfold k;apply aligned_align).
assert(Adr:w2n(k+n2w 64)%w=w2n k+64)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
exists(k+n2w 64)%w;split;[exact Al|split].
- apply aligned_iff in Al;apply aligned_iff;change(w2n k mod 8=0)in Al.
change(w2n(k+n2w 64)%w mod 8=0);rewrite Adr,N.add_mod by discriminate;rewrite Al;reflexivity.
- split;[lia|split;[lia|]].
intros b len Seg;rewrite Adr;exact(proj2(proj1 Gr r Iq)k 64 b len Buf Seg).
Qed.
Theorem Yfxh {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst value ret hp r(owns:word 64->N->Prop):
let regular:=Ydi(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->YC1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
Yo s hp ->Yx r=dst ->YaP s hp r ->Yj s tx 64=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")(YE bs) ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YC1 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Pair Hp Addr Tr Slot T K V Run.
assert(Buf:owns(YE bs)64).
{ apply Cover;left;left;left;unfold Ybq;right;right;right;left;left;left;split;reflexivity. }
exact(Yf3A s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop
(Build_record_table 64 52 56 8)dst(YE bs)value ret owns Cover M Pair
ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)
(Yfxg s bs tx msg fence first owns dst hp r(proj1 Pair)Buf Slot Hp Addr Tr)Slot T K V Run).
Qed.
End QbMh.

Module QbMi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbMe Qb7x QbMf QbMg QbMh Qar QY QT QU QbG QrP QaC QQ Qab Qbs QJ QbL0 QiX QN QG Qaz QaQ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfxi {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
rowfloor kbuf address lo L tab ret:
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let G:=YC1 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in
mapped start ->G s ->Ybw s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->
Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s/\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->G t.
Proof.
intros owns G Ms Pair(prior& (rn&N&_&D&_&R&O&_) &_)Before After IdxLo FloorLo Slot T K Cases.
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDf QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)
as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(Yfxf s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab
M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
destruct(Yfxh en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab value rv next r owns
(fun _ _ W=>W)(path_mapped _ _ _ _ Ms AtE)Pen Hen A Tr Se Te Ke Ve Ev)as(Pfin&_).
exact(Yf1j fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfsW QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Own:owns log YJ)by(left;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity).
refine(Yfxd s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp
M Pair H _ Al(conj(N.le_refl _)Lim)Before After IdxLo FloorLo Own _ _ _ _ Dom Byte _).
*unfold Yo;rewrite Glob;exact H.
*now rewrite Glob.
*now rewrite Glob.
*now rewrite Glob.
*intros;now rewrite Glob.
*intros a _ _;now rewrite Mem.
+destruct(Yfxf s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab
M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
apply(Yf1j fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft).
exact(Yfxe en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 64 52 56 8)tab rv(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)
Se(ex_intro _ next(ex_intro _ r(conj Hen(conj A Tr))))Te Ev).
Qed.
End QbMi.

Module QbMj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QU QbG Qcr Qcl QaC Qd5 QQ Qab Qbs QJ QiX Qoh Qbj QaI QN Qaq Qas Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfxj {F} root(start s t:state 64 F)(r:table_instance)key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcY s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall b len x,owns b len ->YB b len x ->
~(w2n log<=w2n x<w2n log+YJ) ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell Away.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YDf root start s t hp log(Yx r)key value ret M H Lim Fit J Cap T K V At Run)
as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
set(G:=L++(old++fresh)++warm)in*.
assert(Ol:owns log YJ)by(unfold owns,YS,Yah,Ydi,Ybq,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,YZ q c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcA s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->YZ q c k ->YB c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1&L2&L3).
pose proof(proj2(proj1 Gr q I)log YJ c k Ol Sg)as Sp.
apply Jf;unfold YB,YU in*;lia. }
assert(Gen:YcY en next owns G).
{ apply(YkD s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
pose proof(Bnd b len Reg)as Bds.
pose proof(proj1(Yfg _ _)(proj2(proj1 Gr r Ir))b len Reg)as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1&L2&L3).
exact(Ykj en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ apply Jf;unfold YB in Cell;lia. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
End QbMj.

Module QbMk.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ Qth QAE Qawd QtN Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qawh QZD Qcp Qmn Qnq Ql2 QcN Qae QZ QaO QawR Qab Qad QiH Qac QpK QbA Qbb Qbj Qawn QIE QzD Qah Qw2 QlS Qnw QZe QlP QeE Qa9 QIw QeP Qawz QHU QGp QaC QkU Qax0.
Import QJ2 Qax1 Qawe QIV Qa0 ProtectedGlobal QiZ.
Import QKh Qds Qaf QaB QJO QIN Qax2 Qaq Qaa.

Import QKz QED QHZ.

Import QaQ QaH.

Import QHy Qbi.

Import QaxO.

Import QaxP QaxQ.

Import Qax3 Qax5 QaxR QaxS Qax4.


Import QCF QDy Qax6 QaR QaW Qa5 QazQ QaxN QaxI QazR.
Import Parameters.
Import QazS QJG QFk QC6 Qw2 QzD QazT QaI Qbo QfV Qah QazU Qaah QazV Qawr Qaza Qazc Qazd Qaze Qazg Qawy Qazi Qvp QeE Qu1 Qazs Qazt QD0 Qawo Qawp QaS Qawt QT7 QKw Qawx Qcq QG QgO QIE Qb04 QiX QIN Qb05 Qb08 Qb0A Qb0B QTn Qyw QbL0 Qkk Qag Qb0C QbL5 QaxW Qax8 Qax7 QbD.
Import list.

Import QbL6 Qxw QAZ QQr Qb9 QaR QaI QLV Qaya QCF QPP Qcp Qawx Qb08 Qawd QtN QDy QaA Qaq Qd5.
 
Lemma Yfxk {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp buf outer members L:
YmG s tx hp log buf outer members ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yue s bs pl rows n bo arr tx log builder msg fence first L ->
(forall r,List.In r members ->exists q,List.In q L/\Yx q=Yx r) ->
exists owns,Y7 s bs tx msg fence first owns/\owns tx 72/\
(YS bs pl rows n bo arr tx log builder fence first log YJ ->owns log YJ) /\
forall r,List.In r members ->forall b len,YZ r b len ->owns b len.
Proof.
intros D(h&old&fresh&warm&Layout)Ext Cover.
pose proof D as(_&_&_&_&Hp&_&_&_& (_&_&Members&_) &_).
pose proof Layout as(H&Al&Max&BsEnd&TxEnd&Before&Bound&FirstEnd&Bs&Ts&Bl&Tr&W&Group&Nodup&Bounds).
destruct(Ext h old fresh warm Layout)as(G&Ne).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/
exists r,List.In r members/\YZ r b len).
exists owns;split.
- exists h,old,fresh,warm;refine(conj H(conj Al(conj Max(conj BsEnd(conj TxEnd(conj Before(conj Bound(conj FirstEnd(conj Bs(conj Ts(conj Bl(conj Tr(conj W(conj _(conj Nodup _))))))))))))))).
+split;[|exact(proj2 Group)];intros item I;split;[exact(proj1(proj1 Group item I))|].
intros b len c k[O|(r&Ir&Seg)]Piece;[exact(proj2(proj1 Group item I)b len c k O Piece)|].
destruct(Cover r Ir)as(q&Iq&Adr).
assert(Iq':List.In q(L++(old++fresh)++warm))by(apply in_or_app;now left).
pose proof(Members r Ir)as((Ready&_) &_).
assert(Eq:r=q)by(apply(Ya7 s hp h);[exact Ready|exact(proj1(proj1 G q Iq'))|symmetry;exact Adr]).
subst r;exact(proj2 G item q(in_or_app _ _ _(or_intror I))Iq' (fun E=>Ne q item Iq I(eq_sym E))b len c k Seg Piece).
+intros b len[B|(r&Ir&Seg)];[exact(Bounds b len B)|].
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exact(YBL s hp r b len(proj1(Members r Ir))Seg).
- split;[left;left;right;auto|split;[now left|]].
intros r I b len B;right;exists r;auto.
Qed.

 
Import Qb4v.
Lemma Yfxl {F}(s t:state 64 F)
bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm(alternative:Prop):
Yeut s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->
YS bs pl rows n bo arr tx log builder fence first log YJ ->
(forall hp outer members owns,
Y7 s bs tx msg fence first owns ->owns tx 72 ->owns log YJ ->
(forall r,List.In r members ->forall b len,YZ r b len ->owns b len) ->
YmG s tx hp log buf outer members ->YedI s tx hp log outer members rn ->
(exists top c,w2n hp<=w2n top/\(c=rn \/w2n c=w2n rn+1) /\
YmG t tx top log buf outer members/\ YedI t tx top log outer members c) \/alternative) ->
(exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbE/\
YOl t tx floor log buf address prior(w2n c) /\
Yss t log(w2n c)(Yv6 t tx address prior)) \/alternative.
Proof.
intros(N&Cap&Dir&Targets&Layout&Hist&Ext&RegL)Log Update.
destruct(YeZb s tx floor log buf address prior(w2n rn)Dir)
as(hp&outer&members&Reg&Grow&Id&Ds&Ptr&Keys&Inner&Width).
assert(Tables:Yam s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(Yfxk s bs pl rows n bo arr tx log builder msg fence first hp buf outer members L Ds Tables Ext)
as(owns&Group&RegionTx&RegionLog&Coverage).
{ intros r I;apply RegL;apply(proj1(Reg _));exists r;auto. }
assert(History:YedI s tx hp log outer members rn).
{ refine(conj N(conj Cap(conj _(conj Ptr(conj Keys Inner))))).
intros i I;destruct(Targets i I)as(tab&key&prev&W0&W8&W24&K).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold Yv6 in*;rewrite Id;destruct K as[Off|[A|R]];
[now left|right;now left|right;right;exact(proj2(Reg _)R)]. }
destruct(Update hp outer members owns Group RegionTx(RegionLog Log)Coverage Ds History)
as[(top&c&After&C&Dt&Past)|Other];[left|now right].
destruct Past as(Nt&Ct&T&P&K&I).
exists c;split;[exact C|split;[exact Nt|split;[exact Ct|split]]].
- exists top,outer,members;refine(conj Reg(conj _(conj Id(conj Dt(conj P(conj K I))))));lia.
- intros i Below;destruct(T i Below)as(tab&key&prev&W0&W8&W24&Kn).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold Yv6 in*;rewrite<-Id;destruct Kn as[Off|[A|R]];
[now left|right;now left|right;right;exact(proj1(Reg _)R)].
Qed.




Import QLH.
End QbMk.

Module QbMl.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QU QY Qax Qck QaT Qdn QJ Qaf Qac QbO Qdv QgN Qao QgV QaO Qi9 QbQ QcC Qgb Q5H.

Open Scope N_scope.
Local Opaque evaluate.

 


Definition Yfxm(p:prog 64):bool:=match p with
|Dec k _ _(Dec s _ _(DecCall l _ f _(Seq _ _)))=>
bool_decide(k=strlit "klen" /\s=strlit "stride" /\l=strlit "leaf" /\f=strlit "htab_find_leaf")
|_=>false end.
Definition Yfxn f:=bool_decide(f=strlit "htab_del").
Definition Yfxo(p:prog 64):bool:=match p with
|Call(Some(None,None))f[Var Local a;Var Local b]=>bool_decide(f=strlit "htab_del" /\a=strlit "t" /\b=strlit "slot")
|_=>false end.
Definition Yfxp p:=Qdn.invokes_name(strlit "htab_del")p&&negb(Yfxo p).
Definition incorporation_functions:=Eval vm_compute in call_closure 5000[](Qdv.callees Ybo).
Definition Yfxq f:=existsb(fun g=>bool_decide(g=f))incorporation_functions.
Example incorporation_delete_checked:
forallb(YqF Yfxm Yfxn)(functions guestAst)=true/\
forallb(YaG(YhU Yfxm(fun _=>false))(fun _=>true))(functions guestAst)=true/\
forallb(YaG Yfxp Yfxq)(functions guestAst)=true/\
excludes_site Yfxp Yfxq Ybo=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Local Opaque Yi.




 
End QbMl.

Module QbMm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qaf QT QN Qax Qck QQO QjD QaF Qa2 Qao QbU Qih QbMl Qzu Q4A.

Definition journal_body(del:bool):=Yh(if del then guestFn_jdel else guestFn_jset).
Definition update_body(del:bool):=Yh(if del then guestFn_htab_del else guestFn_htab_set).
Definition Yfxr(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition Yfxs(del:bool):=if del then Yfxm else YFF.
Definition journal_helpers:=Eval vm_compute in grow_preparation 16
(source_callees(journal_body true)++source_callees(journal_body false)).
Definition Yfxt:=Ydr journal_helpers.
Local Lemma Yfxu del writer:
let mark:=Y1a(Yfxr writer)in
forallb(YaG mark Yfxt)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Yfxt)(functions guestAst)=true/\
excludes_site(fun _=>false)Yfxt(journal_body del)=true.
Proof. destruct del,writer;vm_compute;repeat split;reflexivity. Qed.

Theorem Yfxv {F} del writer(s en:state 64 F):
code s=Yi ->reached(journal_body del)s(update_body writer)en ->
del=writer/\ exists site caller args ls rt,
lreach(journal_body del)s site caller/\YN site(Yfxr writer)args/\
QJ.entry_call caller(Yfxr writer)args(update_body writer)ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros C At.
assert(Origins:forallb(YqF(Yfxs writer)(fun f=>bool_decide(f=Yfxr writer)))(functions guestAst)=true/\
forallb(YaG(YhU(Yfxs writer)(fun _=>false))(fun _=>true))(functions guestAst)=true).
{ destruct writer;[exact(conj(proj1 incorporation_delete_checked)(proj1(proj2 incorporation_delete_checked)))|exact setter_incoming_checked]. }
destruct(Yf8(Yfxs writer)(fun _=>false)(fun f=>bool_decide(f=Yfxr writer))
(proj1 Origins)(proj2 Origins)(journal_body del)s en(update_body writer)C
ltac:(destruct writer,del;reflexivity)ltac:(destruct writer,del;reflexivity)At ltac:(destruct writer;reflexivity))
as(site&caller&Path&_& [No|(f&args&ls&rt&Name&Call&Enter&Eq)]);[discriminate No|].
apply bool_decide_spec in Name;subst f.
destruct(Yfxu del writer)as(Marks&Calls&Root).
assert(M:Y1a(Yfxr writer)site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity. }
pose proof(YMG _ _ _ _ _ _ Marks Calls Root C Path M)as L.
split;[|exists site,caller,args,ls,rt;auto].
destruct del,writer;try reflexivity;exfalso;refine(YmZ _ _ _ _ _ _ _ L Call);vm_compute;reflexivity.
Qed.
End QbMm.

Module QbMn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbMm Qzu QIz QLH QJ Qaf QT QN Qcp QeP Qa5 Qaq QPP Qas QaI QaxW QaW QaxV QapG Qax6 QgD Qb9 QkU QgO QaO Qbb QaH QvB Qih QQb Qbi Qd5 Qak QZ Qae QaxE QaxI QAE Qth Qa2 Qad QaC Qao QQ QY QU QIE QeE Q4A.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yfxw {F} del(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp rn off tab:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
YtQ s tx log ->Yo s hp ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
List.In off[16;48;64] ->Yan s tx off tab ->Ya s(strlit "t")tab ->
w2n log+YJ<=w2n tab ->YAk(QbMm.journal_body del)s log.
Proof.
intros M R Hist H N J Cap Before After Ix Slot T Floor.
destruct(Hist hp rn H N off Ix)as(r&Cell&Tr&Apart&_).
rewrite(proj2 Slot)in Cell;injection Cell as Adr.
assert(Layout:forall writer en,reached(QbMm.journal_body del)s(update_body writer)en ->
if writer then YeMH en log else YeMG en log).
{ intros writer en At.
destruct(Yfxv del writer s en(proj1 M)At)as(<- &site&y&args&ls&rt&L&Call&Enter& ->).
assert(Prefix:Yam y bs pl rows n bo arr tx log builder msg fence first/\
Ya y(strlit "t")tab/\Yxi s y hp log/\mapped y).
{ destruct del;[eapply YeXN|eapply YeXM];eassumption. }
destruct Prefix as(Ry&Ty&Frame&My).
destruct(targ(QbMm.journal_body del)s site y(Yfxr del)args
ltac:(destruct del;[exact(proj2 journal_targs)|exact(proj1 journal_targs)])L Call)as(rest& ->).
pose proof(YeVs y(Yfxr del)(strlit "t")rest _ ls rt ltac:(destruct del;cbn;tauto)(proj1 My)Enter)as Tc.
assert(Te:Ya(set_locals ls(dec_clock y))(strlit "t")(Yx r)).
{ unfold Ya in*;rewrite Tc,<-Adr;exact Ty. }
destruct Ry as(top&old&fresh&warm&Lay).
pose proof Lay as(Hp&_&Max&_&BoundTx&BoundFence&BoundMsg&BoundFirst&_&_&_&TxRows&_&Gr&_).
destruct(YeMn off Ix)as(i&spec&AtSpec&Off&_).
destruct(YDw _ _ _ i spec TxRows AtSpec)as(q&AtQ&SlotQ&_).
assert(Same:Yj y tx off=Yj s tx off).
{ rewrite<-Off;exact(YeXP s y bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After
(List.nth_error_In _ _ AtSpec)Frame). }
destruct SlotQ as(_&CQ);rewrite Off,Same,(proj2 Slot)in CQ;injection CQ as AQ.
assert(TrY:YaP y hp r).
{ eapply(Yep s y hp r Tr(YbD _ _ _ _(Yac _ _ _ _ L))
(QQb.reached_byte_order _ _ _ _(Yac _ _ _ _ L))).
intros b len a Seg W;pose proof(YBL s hp r b len Tr Seg)as(_&_&End).
pose proof(Apart log YJ b len(conj eq_refl eq_refl)Seg)as Gap.
unfold YU in Gap;unfold YB in W;apply Frame;lia. }
assert(Member:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
pose proof(proj1(proj1 Gr q Member))as Ready.
assert(Eq:r=q)by(apply(Ya7 y hp top r q(proj1 TrY)Ready);congruence).
subst q.
assert(TrE:YaP(set_locals ls(dec_clock y))top r)by(exact(YhG y(set_locals ls(dec_clock y))top r eq_refl eq_refl eq_refl(conj Ready(proj2 TrY)))).
destruct del.
- exists top,r;split;[exact TrE|split;[exact Te|congruence]].
- destruct Enter as(vs&_&Lookup&_);rewrite(proj1 My)in Lookup.
destruct(YZ7 vs ls rt Lookup)as(_&key&value&_&_&K&V).
exists top,r,key,value;split;[exact TrE|split;[exact Hp|split;[exact Max|split;[exact Te|]]]].
split;[exact K|split;[exact V|split;[congruence|lia]]]. }
split;[exact(Layout false)|exact(Layout true)].
Qed.
End QbMn.

Module QbMo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbMk QbMn QbMm Qb4v Qxw QLH QAZ QaI QaA QaR Qd5 Qw2 QbL6 QJ QQ QG QN QT QaxW Qb0C QbL5 QkU QDy Qad QaH QtN QJ2 QaC Qac QU QY Qas Qab QED QCF QaxI Qa5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yfxx {F} (del:bool) (start s t:state 64 F)
bs pl rows n bo arr tx floor log buf address builder msg fence first ret rn prior L h old fresh warm off tab:
let body:=if del then Yh guestFn_jdel else Yh guestFn_jset in
mapped start ->reached QG.entry_call start body s ->
Yeut s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
List.In off[16;48;64] ->Yan s tx off tab ->Ya s(strlit "t")tab ->w2n log+YJ<=w2n tab ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbE/\
YOl t tx floor log buf address prior(w2n c) /\
Yss t log(w2n c)(Yv6 t tx address prior).
Proof.
intros body M At Live Before End Ix Slot T Floor Run.
assert(Region:YS bs pl rows n bo arr tx log builder fence first log YJ)
by(left;left;right;right;right;left;right;auto).
match goal with|- ?Goal=>enough(Choice:Goal \/False)by tauto end.
refine(Yfxl s t bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm False Live Region _).
intros hp outer members owns Group Tx Log Coverage D History.
pose proof(YeMo s bs tx hp log buf outer members msg fence first owns off tab Group Tx Log Coverage D T Ix Slot)as Target.
assert(Good:Yv6 s tx(Yx outer)members tab hp)by(left;exists off;auto).
pose proof D as(_&_&_&_&Hp&_&J&Cap&_).
pose proof Live as(N&_&_&_&Layout&OH&_).
assert(Tables:Yam s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yfxw del s bs pl rows n bo arr tx log builder msg fence first hp rn off tab
Ms Tables OH Hp N J Cap Before End Ix Slot T Floor)as Updates.
destruct(Yfsc del start s(proj1 M)At)as(tab0&key&_&K&V).
pose proof Group as(top&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Bounds tx 72 Tx)as(Low&_&Bound);destruct(Bounds log YJ Log)as(LogLow&_).
left;destruct del.
- exact(Yfsb s t tx hp log buf outer members rn tab key ret Ms Bound Low LogLow End D History T K Good Target Updates Run).
- destruct(V eq_refl)as(value&Value).
destruct(YedQ s t tx hp log buf outer members rn tab key value ret Ms Bound Low LogLow End D History T K Value Good Target Updates Run)
as(stop&c&Grow&Inc&Dir&Last).
exists stop,c;exact(conj Grow(conj(or_intror Inc)(conj Dir Last))).
Qed.
End QbMo.

Module QbMp.
Import QbMj QaA Qaq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QJ QQ Qad Qae Qab QG QaI Qaq QaH QaC Qa5 QeP Qcp QiH Qb9 Ql2 QLH QFX QML QOy QPg QQm QajC Qb0D Qxw QazO QbMo Qb4v QaxW Qb0I Qaxa QgD QaQ QrX FirstDirectRows QkU Qak QIz Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbj QP0 Qcr Qbs QaA QbG Qcl QlP QoX Qkk QIE QajC QgO QaxV Qah Qb0H QiZ Qag QCF QkU Qcp QZ QrP Qb4C.
Theorem Yfxy {F}(start s t:state 64 F)off tab key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x:state 64 F=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
reached QG.entry_call start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
List.In off[16;48;64] ->Yan s tx off tab ->P s ->
w2n log+YJ<=w2n tab ->
P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K Ioff Slot Live Floor.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pfloor).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(W:Yeut s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)
by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(Yfxx true start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab
Ms At W Before After Ioff Slot T Floor Run)as(c&_&Nt&Capt&Dt&Tgt).
destruct D as(h0&outerMap&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&_&_&_&H0&_&Jl&Jc&_).
pose proof(Yc0 s hp h0 H H0)as ->.

assert(Fit1:w2n rn+1<dimword 64)by(change YbE with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r&Sr&Trw&Apl&_).
assert(Ar:Yx r=tab)by(destruct Slot as(_&Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y3p s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(G:=L++(old++fresh)++warm)in*.
assert(IoG:List.In r G)by(apply in_or_app;right;exact Ir).
set(Region:=fun b len=>(b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/
exists q,List.In q G/\Yx q<>Yx r/\YZ q b len).
assert(Ol:owns log YJ)by(unfold owns,YS,Yah,Ydi,Ybq,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,YS,Yah,Ydi,Ybq;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,YZ q c0 k ->88<=w2n c0/\24<=k/\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcA s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->YB b len x ->w2n x+8<=w2n hp/\~(w2n log<=w2n x<w2n log+YJ)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,YS,Yah,Ydi,Ybq;left;left;left;split;reflexivity))as(_&_&B3).
unfold YB in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_&_&B3);unfold YB in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,YS,Yah,Ydi,Ybq;right;split;reflexivity))as(_&_&B3).
unfold YB in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_&_&B3).
pose proof(proj2(proj1 Gr q I)log YJ b len Ol Sg)as Sp.
unfold YB,YU in*;split;lia. }
assert(OutO:forall b len x,Region b len ->YB b len x ->~YDH r x).
{ intros b len x Rg Cx(b' &n' &Sg&C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&Nq&Sq)]]].
- pose proof(proj2(proj1 Gr r IoG)bs 80 b' n' ltac:(unfold owns,YS,Yah,Ydi,Ybq;left;left;left;split;reflexivity)Sg)as Sp.
unfold YB,YU in*;lia.
- pose proof(proj2(proj1 Gr r IoG)tx 72 b' n' Otx Sg)as Sp;unfold YB,YU in*;lia.
- pose proof(proj2(proj1 Gr r IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,YS,Yah,Ydi,Ybq;right;split;reflexivity)Sg)as Sp.
unfold YB,YU in*;lia.
- pose proof(proj2 Gr r q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold YB,YU in*;lia. }
set(Q:=fun u:state 64 F=>YtQ u tx log/\(forall b len x,Region b len \/(owns b len/\~(w2n log<=w2n x<w2n log+YJ)) ->YB b len x ->memory u x=memory s x) /\
exists stop,Yo u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\YaP u stop r).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox&Kx&stop&Px&Ax&Sx&Trx);split;[exact(YeZn x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold Yo;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(YhG x y stop r Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)Trw)))]]).
destruct(Yedk Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)
as(Ot&Kt&stop&Pt&At' &Span&Trt).
{ intros en u v Ncap OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:YaP en top0 r).
{ apply(YWL en hp top0 r);[|exact(proj1 S0e)].
apply(Yep s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(YiI s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YB in C;lia|].
pose proof(Apl log YJ b len(conj eq_refl eq_refl)Sg)as Sp;unfold YU,YB in*;lia. }
assert(Tn':Ya en(strlit "t")(Yx r))by(rewrite Ar;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+YJ<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=YbE).
{ rewrite w2n_add_small by exact Fit1;lia. }
assert(TxCell:forall j,j+8<=72 ->Yj en tx j=Yj s tx j).
{ intros j Lo;unfold Yj.
assert(Wa:w2n(tx+n2w j)%w=w2n tx+j)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(SlotEn:Yj en tx off=Word tab).
{ rewrite TxCell;[exact(proj2 Slot)|cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia]. }
split;[|split].
- exact(proj2(YeZy en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off
Ren OHen After Cc Cen Ioff ltac:(rewrite SlotEn;exact Tn)Men Run2 Cu)).
- pose proof(YvG en u r top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x[Rg|(Owned&Away)]Cx.
+rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1&B2);exact(OldEn x B1 B2).
+rewrite(Wd x).
*apply OldEn;[pose proof(Bnd b len Owned);unfold YB in Cx;lia|exact Away].
*intros(b' &n' &Sg&C').
pose proof(proj2(proj1 Gr r IoG)b len b' n' Owned Sg)as Sp.
unfold YB,YU in*;lia.
- destruct(Yd5u en u top0 r v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct&Lt).
exists top0;split;[unfold Yo in*;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq&Wq&Wide&_);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qah.Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(destruct Dt as(_&_&_&_&_&_& (Ts2&_) &_);rewrite Ts,Ts2;reflexivity).
destruct(YecA s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r stop Lay Gr Ne Ir Pt At' Span Gbs Gts Dom Byt(fun b len a Reg=>Kt b len a(or_introl Reg))
eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt&Et).
split.
2:{ intros b len a Owned Cell Away;exact(Kt b len a(or_intror(conj Owned Away))Cell). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QbMp.

Module QbMq.
Import QbMj QaA Qaq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QJ QQ Qad Qae Qab QG QaI Qaq QaH QaC Qa5 QeP Qcp QiH Qb9 Ql2 QLH QFX QML QOy QPg QQm QajC Qb0D Qxw QazO QbMo Qb4v QaxW Qb0I Qaxa QgD QaQ QrX FirstDirectRows QkU Qak QIz Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZ QrP Qb4C.
Theorem Yfxz {F}(start s t:state 64 F)off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x:state 64 F=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
List.In off[16;48;64] ->Yan s tx off tab ->P s ->
w2n log+YJ<=w2n tab ->
(forall hp r,Yo s hp ->Yx r=tab ->YaP s hp r ->
YoP tab hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcZ(table_arrays_at r))(table_stride r)key(Yau r)) ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K V Ioff Slot Live Floor RQ.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pfloor).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(W:Yeut s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)
by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(Yfxx false start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab
Ms At W Before After Ioff Slot T Floor Run)as(c&_&Nt&Capt&Dt&Tgt).
destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&_&_&_&H0&_&Jl&Jc&_).
pose proof(Yc0 s hp h0 H H0)as ->.

assert(Fit1:w2n rn+1<dimword 64)by(change YbE with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r&Sr&Trw&Apl&_).
assert(Ar:Yx r=tab)by(destruct Slot as(_&Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y3p s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
pose proof(RQ hp r H Ar Trw)as Query;rewrite<-Ar in Query.
destruct(YeZw QG.entry_call start s t hp log rn tab ret M H Lim ltac:(lia)Jl Jc N T Al At Run)
as(_&_&_&_&_&_&Room&_).
set(Q:=fun u:state 64 F=>(Yam u bs pl rows n bo arr tx log builder msg fence first/\YtQ u tx log) /\
exists stop r',Yo u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx r'=Yx r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaP u stop r' /\
(forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r')).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb((Rx&Ox) &stop&r1&Px&Ax&Sx&E1&E2&E3&Tx1&Apx).
split;[split;[exact(YhH x y _ _ _ _ _ _ _ _ _ _ _ _ Rx Mm Gg Dd Bb)|exact(YeZn x y tx log Mm Gg Dd Bb Ox)]|].
exists stop,r1;refine(conj _(conj Ax(conj Sx(conj E1(conj E2(conj E3(conj(YhG x y stop r1 Mm Dd Bb Tx1)Apx))))))).
unfold Yo;rewrite Gg;exact Px. }
destruct(Yec3 Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key value ret Ms R O H Al Jl Jc N Fit1 T K V At Run Before After QEq)
as((Rt&Ot) &stop&r' &Pt&At' &Span&Ea&Eb&Es&Rd0&ApT).
{ intros en u v OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Vn Run2 Cu.

assert(Tre:YaP en top0 r).
{ apply(YWL en hp top0 r);[|exact(proj1 S0e)].
apply(Yep s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(YiI s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YB in C;lia|].
pose proof(Apl log YJ b len(conj eq_refl eq_refl)Sg)as Sp;unfold YU,YB in*;lia. }
assert(Tn':Ya en(strlit "t")(Yx r))by(rewrite Ar;exact Tn).
assert(QueryEn:YoP(Yx r)top0(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcZ(table_arrays_at r))(table_stride r)key(Yau r))by(eapply YeN8;[exact Query|exact(proj1 S0e)]).
assert(SlotEn:Yj en tx off=Word(Yx r)).
{ destruct(YeMn off Ioff)as(i&spec&S&Off&_).
pose proof(YeXP s en bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After
(List.nth_error_In _ _ S)OldEn)as Keep.
change(Yj en tx(record_offset spec)=Yj s tx(record_offset spec))in Keep;rewrite Off in Keep;now rewrite Keep. }
split.
{ assert(Capacity:w2n(rn+n2w 1)%w<=YbE)by(rewrite w2n_add_small by exact Fit1;lia).
apply(YeZj en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off key value Ren OHen Before After Low Capacity Cen Ioff).
- intros h2 q H2 AtQ Tq;rewrite SlotEn in AtQ;injection AtQ as AQ.
pose proof(Yc0 en top0 h2 H0e H2)as SameHeap;subst h2.
assert(Eq:r=q)by(eapply(Ya7 en top0 top0);[exact(proj1 Tre)|exact(proj1 Tq)|exact AQ]).
now subst q.
- rewrite SlotEn;exact Tn'.
- exact Kn.
- exact Vn.
- exact Men.
- exact Run2.
- exact Cu. }
destruct(Yec1 en u r top0 key value v Tre H0e A0e(proj2 S0e)QueryEn Men Tn' Kn Vn Run2)
as(stop&r1&P1&A1&S1&E1&E2&E3&T1&Ap1).
assert(Sp1:w2n hp<=w2n stop<=w2n Yz)by(split;[exact(N.le_trans _ _ _(proj1 S0e)(proj1 S1))|exact(proj2 S1)]).
exists stop,r1;refine(conj P1(conj A1(conj Sp1(conj E1(conj E2(conj E3(conj T1 _))))))).
intros X AX BX;apply Ap1;[exact AX|intros b n0 Xb;eapply N.le_trans;[exact(BX b n0 Xb)|exact(proj1 S0e)]]. }
pose proof(proj1 Rd0)as Rd.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
pose proof Rt as(h2&o2&f2&w2&Lay2).
pose proof Lay2 as(_&_&_&_&_&_&_&_&Gb2&Gt2&_).
pose proof Lay as(_&_&_&_&_&_&_&_&Gb1&Gt1&_).
assert(Tr:Ya s(strlit "t")(Yx r))by(rewrite Ar;exact T).
assert(IrG:List.In r(L++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
pose proof(YedR QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run)as Kt.
destruct(YecA s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r' stop Lay Gr Ne Ir Pt At' Span
ltac:(rewrite Gb2,Gb1;reflexivity)ltac:(rewrite Gt2,Gt1;reflexivity)Dom Byt
Kt
Ea Eb Es Rd ApT)as(_&Et).
split.
2:{ exact(Yfxj QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L
Lay Gr IrG Before After Ms Jl Jc Tr K V At Run). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QbMq.

Module QbMr.
Import QbMj QaA Qaq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbMq Qxw QrX Qb94 QN QT QJ QQ QG QY QU Qad Qaz QaC Qd5 Qak Qas QaH QaxV QaW QaQ Qbb Qb9 QaI Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QrP.
Theorem Yfy0 {F}(start s t:state 64 F)tab value ret
bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->
reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->Ya s(strlit "value")value ->
Yan s tx 64 tab ->w2n log+YJ<=w2n tab ->P s ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a).
Proof.
intros P M Before Low After At Run T K V Slot Floor Live.
refine(Yfxz start s t 64 tab(YE bs)value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia)Low Before After At Run T K V ltac:(cbn;tauto)Slot Live Floor _).
intros hp r Hp Adr Tr.
destruct Live as(_& (_&_&_&_&_& (top&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
pose proof(Yc0 s hp top Hp H)as Eq;subst top.
destruct(YDw _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yj s tx 64=Word(Yx q))in Val;rewrite(proj2 Slot)in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(E:r=q)by(eapply(Ya7 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;rewrite<-Adr.
apply(Yf5L s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Iq).
change(Yau r=52)in Width;lia.
Qed.
End QbMr.

Module QbMs.
Import QbMj QaA Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QDI QY QT QU QIz Qvz QrP Qh3 QaC QaH QQ QbMp QiA Qaf Qao QbL6 QJ QaxV QN QG Qaz QaQ QbMr Qay Qamn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Lemma Yfy1 {F}(u:state 64 F)f arg rest b ls rt key:
code u=Yi ->f=strlit "jset" \/f=strlit "jdel" ->
Ya u(strlit "k")key ->
QJ.entry_call u f(arg::Var Local(strlit "k")::rest)b ls rt ->
Ya(set_locals ls(dec_clock u))(strlit "key")key.
Proof.
intros C Kind K(vs&A&L&_).
cbn[extra.OPT_MMAP]in A.
destruct(eval u arg)as[v|];[|discriminate].
unfold Ya in K;cbn[eval]in A;rewrite K in A.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in A;[|discriminate];injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(S:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
assert(D:FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_jdel,One)))by(vm_compute;reflexivity).
destruct Kind as[->| ->];[rewrite S in L|rewrite D in L].
all:destruct(_&&_)%bool eqn:Sh in L;[injection L as _<- _|discriminate L].
all:apply andb_true_iff in Sh as(_&R);apply bool_decide_spec in R.
all:repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
all:match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Definition Yfy2:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)]).

Theorem Yfy3 {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let args:=Yfy2::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->
Ya u(strlit "k")(YE bs) ->
(forall tab,Yj u tx 64=Word tab ->w2n log+YJ<=w2n tab) ->
P u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory u a).
Proof.
intros args site P M At Kind Before Low After Key Floor Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbC _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2u _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeXU u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy1 u f Yfy2 rest b ls rt _ C Kind Key En)as K.
destruct(YDw _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&_& (Dom&_) &_).
set(en:=set_locals ls(dec_clock u))in*.
assert(SlotE:Yan en tx 64 tab)by exact(conj Dom Slot).
pose proof(YcN u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
assert(Back:P z ->P(empty_locals(set_locals(locals u)z)))by exact(YcN z(empty_locals(set_locals(locals u)z))bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl).
assert(Post:P z/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory z a=memory en a));[|exact(conj(Back(proj1 Post))(proj2 Post))].
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiA.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXW)as ->.
destruct(Yfsc false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
exact(Yfy0 start en z tab val v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M Before Low After Visit Body T K V SlotE(Floor tab Slot)Inp).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXX)as ->.
exact(Yfxy start en z 64 tab(YE bs)v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia)Low Before After Visit Body T K ltac:(cbn;tauto)SlotE Inp(Floor tab Slot)).
Qed.
End QbMs.

Module QbMt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qb7x QDI QbMi QbMs Qar QU QbG QIz Qvz QrP Qh3 QaC QQ QiA Qaf Qao QbL6 QJ QN QG Qaz Qay Qamn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem Yfy4 {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet stop:
let args:=Yfy2::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
let owns:=Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop in
let G:=YC1 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=lower ->
Ya u(strlit "k")(YE bs) ->
Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
G u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site builder owns G M At Kind Before After IdxLo FloorLo Key Rows Pair Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbC _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2u _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeXU u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy1 u f Yfy2 rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcN u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
pose proof(Yf1j u en bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl Pair)as Pe.
apply(Yf1j z(empty_locals(set_locals(locals u)z))bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl).
refine(Yfxi start en z bs pl rows n bo arr tx log buf cell dir lower msg fence first packet stop
floor kbuf address lo L tab v M Pe Inp Before After IdxLo FloorLo Slot T K _).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiA.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXW)as ->.
destruct(Yfsc false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXX)as ->.
right;exact(conj Visit Body).
Qed.
End QbMt.

Module QbMu.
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
Import Qb8x Qb8m Qb95 QrX QOX QrP QaC Qbc QN Qaz Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.



Theorem YEa {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YJ<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdH s t(w2n buf)52 ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros buf Low High After G D B W Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Keep:forall a,Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(Yf5M s bs pl rows n bo arr tx log builder msg fence first kbuf a RM Low High ltac:(lia)I)as Away.
apply W;fold buf in Away;lia. }
assert(Pt:Yo t hp)by(unfold Yo;now rewrite G).
destruct(Yec7 s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A
(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G)ltac:(now rewrite G)RM Ext)as((top&old' &fresh' &warm' &New) &Et).
pose proof(Yc0 t hp top Pt(proj1 New))as E;subst top.
refine(Yf4M s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New(N.le_refl _)After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(Yf5B s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QbMu.

Module QbMv.
Import Qb8l QbMe QbMt Qb7x Qar QbG Qbs QaA Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbJ Qbg QaB QDI QbMu QbHl QbEg QbMs QdZ QY QT QU QtB QdI QrX QrP QZ Qmy Qzw Qh3 QaC QQ Qa8 Qaw Qab QE9 QiA QJ Qac Qaa QN Qa2 QG Qaz Qby QFg Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Definition beacon_pair_step {F}bs pl rows n bo arr tx log builder msg fence first(s t:state 64 F):Prop:=
forall buf cell dir lower packet last,builder=BuilderKeyBuffer buf ->
w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=lower ->
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet last in
let G:=YC1 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in
G s ->G t.

Theorem Yfy5 {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret:
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start Yz4 e ->
Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
(forall tab,Yj e tx 64=Word tab ->w2n log+YJ<=w2n tab) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(Yz4,e)=(Some(panSem.Return ret),t) ->P t/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory e a).
Proof.
intros P M0 At(Early&_)KeyGap After Sk Floor So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite YEN in Hi;lia).
cbn[Yz4 Yh guestFn_set_transient_storage body]in Run.
destruct(Ywr Yz4 e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh3.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXa)as ->.
destruct(Yjp(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YEU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbQ 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YEa e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(Pair2:beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e x2).
{ intros buf cell dir lower packet last ->IdxLo FloorLo owns Inv Pair.
refine(Yf4K e x2 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns
(YE bs)52 M Pair R ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_intror Early)_
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W).
exists(YE bs),64;split;[left;left;unfold Ybq;right;right;right;left;left;left;split;reflexivity|lia]. }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite Yq by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,Yj x2 tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab S;apply Floor;unfold Yj in*;rewrite W in S by(right;lia);exact S. }
set(Post:=fun u:state 64 F=>P u/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e u/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory u a=memory e a)).

assert(Move:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Eq(R0&PairX&Cells);split;[exact(YcN x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After Eq R0)|].
split.
- intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
exact(Yf1j x y bs pl rows n bo arr tx log buf cell dir msg fence first lower owns Eq
(PairX buf cell dir lower packet last E IdxLo FloorLo Pair)).
- intros b len a Rg Cell Away Gap;rewrite(f_equal(@memory 64 _)Eq:memory y=memory x);exact(Cells b len a Rg Cell Away Gap). }
lazymatch goal with|- P ?st/\ _=>change(Post st)end.
eapply(Move t2);[reflexivity|].
destruct(YfiN _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- destruct(Yfy3 start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before Low After K2 F2 R2 Ey)as(Done&Cells).
split;[exact Done|split;[|intros b len a Rg Cell Away Gap;exact(eq_trans(Cells b len a Rg Cell Away)(W a Gap))]].
intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
exact(Yfy4 start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After IdxLo FloorLo K2 R2 I2 Ey).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdT(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y8r _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnF in D.
injection D as<-;injection E as<-;apply YeN3;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(Yww x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(F5:forall tab,Yj x5 tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab S;apply F2;unfold Yj in*;rewrite Keep in S by lia;exact S. }
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
destruct(Yfy3 start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before Low After K5 F5 R5 Rest)as(Done&Cells).
+split;[exact Done|split].
{ intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
assert(P2:Yo x2 h).
{ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
assert(P5:Yo x5 stop)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(M2:mapped x2)by exact(path_mapped _ _ _ _ M(Yac _ _ _ _ L2)).
assert(I5:Inv x5).
{ refine(Yfxd x2 x5 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns h stop
M2 I2 P2 P5 _ ltac:(lia)Before After IdxLo FloorLo _ _ _ _ _(eq_trans D5 D4') (eq_trans B5 B4) (fun a B _=>Keep a B)).
- unfold stop,Yab;apply aligned_align.
- left;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity.
- apply RestG;discriminate.
- apply RestG;discriminate.
- apply RestG;discriminate.
- intros[];apply RestG;discriminate. }
exact(Yfy4 start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After IdxLo FloorLo K5 R5 I5 Rest). }
intros b len a Rg Cell Away Gap.
rewrite(Cells b len a Rg Cell Away),<-(W a Gap);apply Keep.
pose proof(Bnd b len Rg);unfold YB in Cell;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QbMv.

Module QbMw.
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
Import Qbg Qag QcD QdP Qbw QDT Qbq QaU Qbh Qa8 Qao Qab Qaf QhT Qa2.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->Yhx root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem Y0G:YeR Ysu allow root=true ->
forall r t,P start ->evaluate(root,start)=(r,t) ->YaW r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\mapped u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Mu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Mu&Du&Bu&Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YQ q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(Calls:forall site f args,allow f=true ->YN site f args ->Yhx root start Lift site f args).
{ intros site f args Write Here x b ls rt r t At L Enter E Flow.
pose proof(Yac _ _ _ _ At)as Reach.
pose proof(path_mapped _ _ _ _ mapped_start Reach)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ Reach)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[exact Mt|].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t(reached_root _ _)E)as(D&B);apply(Get t D B).
eapply(ProofBatch0063.QhT.YdiB root start Lift Same(proj1 mapped_start)allow Calls root Check start r t).
- constructor.
- exists start;repeat split;try reflexivity;try exact Init;apply mapped_start.
- exact E.
- exact Flow.
Qed.
End effect_proof.

Import QbMe QbMv Qb7x QbR Qbs QaC Qoy Qac.
Lemma Yfy6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros M Before After Dom Byte Keys Index Words buf cell dir floor packet stop ->IdxLo FloorLo owns G Pair.
pose proof(proj1 Pair)as(hp&_&_&_&H&A&Max&_).
refine(Yfxd s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp
M Pair H _ A(conj(N.le_refl _)Max)Before After IdxLo FloorLo _ _ _ _ _ Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact H.
- left;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros[];[exact Index|apply Keys;cbn;tauto].
- intros a Bound _;apply Words;exact(N.le_trans _ _ _ Bound Max).
Qed.
Lemma Yfy7 {F}(x y z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let P:=beacon_pair_step bs pl rows n bo arr tx log builder msg fence first(F:=F)in
P x y ->P y z ->P x z.
Proof.
intros P A B buf cell dir floor packet stop E I L owns G Pair.
exact(B buf cell dir floor packet stop E I L(A buf cell dir floor packet stop E I L Pair)).
Qed.
Lemma Yfy8 {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yl y=Yl x ->
beacon_pair_step bs pl rows n bo arr tx log builder msg fence first x y.
Proof.
intros Frame buf cell dir floor packet stop E I L owns G Pair.
exact(Yf1j x y bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Frame Pair).
Qed.
End QbMw.

Module QbMx.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QOJ QanM QmY QT QtS Qzu QeA QjV Qao Qac QN Qa2.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.

Definition YG2 f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["stack_pop";"u256_to_be32";"is_warm_storage_key";"charge_gas";"warm_storage_key"]).
Definition Yfy9:=YuS(strlit "v").
Definition YfyA:=Eval vm_compute in match first_mark_before_call Yfy9(strlit "get_storage")
(Yh guestFn_op_sload)with Some p=>p|None=>Skip end.
Local Example before_storage_checked:contextual_prefix_check(fun _=>false)Yfy9 YG2
(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YfyB {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=Yi ->P(Yl h) ->
YlC(Yh guestFn_op_sload)h P YG2 ->
lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->
P(Yl x) /\site=YfyA.
Proof.
intros C Init Calls At Here.
destruct(Yyh Yfy9(strlit "get_storage") (Yh guestFn_op_sload)
YfyA h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydte _ h P(fun _=>false)Yfy9 YG2 _ _ _ _ C
ltac:(intros p Bad;discriminate)Calls Prefix before_storage_checked(lr0 _ _)Init)as Ready.
unfold YfyA in Rest.
apply YgU in Rest;destruct Rest as[[-> ->]|(b&ls&rt&v&u&_&_&_&_&Later)].
- split;[exact Ready|reflexivity].
- exfalso;refine(YmZ _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QbMx.

Module QbMy.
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
Import QaA Qb8x Qb8m QFX QrX QOX QrP QaC Qd5 Qbc Qbs QaI QN Qaq Qas Qad Qcp.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.



Theorem YfyC {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a(buf:word 64):
Yam s bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n a+8<=w2n buf \/w2n buf+32<=w2n a.
Proof.
intros(hp&old&fresh&warm&Layout)Low BsBuf Log Tx Fp.
change(Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H&_&_&_&TxEnd&Fence&_&_&_&_&_&_&_&Group&_).
assert(Buf:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r&b&len&Row&Seg&Cell)]]]];unfold YB in*;try lia.
assert(Away:YU(n2w 88) (w2n bs+80-88)b len);[|unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia].
destruct Row as[(h&os&fs&ws&L&Lay&Ext&I)|[(h&off&Ptr&O&Field&Trunc)|(h&outer&peers&Dir&InRow)]].
- destruct(Ext h os fs ws Lay)as(G&_);exact(proj2(proj1 G r I)_ _ b len Buf Seg).
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Y3p s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)_ _ b len Buf Seg).
- destruct Dir as(_&_&_&_&_&_&_&_& (Outer&Bound&Rows&_) &_).
assert(Head:w2n log<=w2n(Yx r) /\YaP s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R&_&B&_);split;[lia|exact R]]. }
destruct Head as(B& ((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)).
destruct Lay as((K&Nend&Oend) &Key&KeyEnd&_).
unfold YU;change(w2n(n2w 88:word 64))with 88;left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Theorem YfyD {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L(buf:word 64):
88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdH s t(w2n buf)32 ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Low High Before After G D B W Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Keep:forall a,Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(YfyC s bs pl rows n bo arr tx log builder msg fence first kbuf a buf RM Low High Before ltac:(lia)I)as Away.
exact(W a Away). }
assert(Pt:Yo t hp)by(unfold Yo;now rewrite G).
destruct(Yec7 s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A
(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G)ltac:(now rewrite G)RM Ext)as((top&old' &fresh' &warm' &New) &Et).
pose proof(Yc0 t hp top Pt(proj1 New))as E;subst top.
refine(Yf4M s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New(N.le_refl _)After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(Yf5B s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QbMy.

Module QbMz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QaA QgG Qbd QY QZ QaH Qd5 Qa8 QsN Qb9 QaI QN Qaq Qas Qaz Qad Qbt QeP Qcp Qae.
Open Scope N_scope.


Local Opaque evaluate Yi.

Lemma YfyE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr(kb:word 64):
Yam s bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n Yz ->
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
memory t a=memory s a) ->
YeS s bs addr ->YeS t bs addr.
Proof.
intros(h&old&fresh&warm&Layout)K88 Fit
(Lo&End)Gl Dom Byte W.
pose proof Layout as(H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Keep:forall hp q,Yo s hp ->Yan s bs 72(Yx q) ->YaP s hp q ->
Yo t hp/\Yan t bs 72(Yx q) /\YaP t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready&Away).
assert(q=actual)by(apply(Ya7 s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yj s bs 72=Word(Yx actual))in Cell;congruence).
subst q;split;[unfold Yo;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite W;[exact(proj2 Slot)| | |]].
all:rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- apply(Yep s t hp actual Row Dom Byte).
intros b len a Seg Point.
pose proof(Ys0 s bs pl rows n bo arr tx log builder msg fence first h old fresh warm Layout a
(or_intror(or_intror(or_intror(ex_intro _ actual(ex_intro _ b(ex_intro _ len(conj Ia(conj Seg Point)))))))))as Below.
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(Away _ _ _ _ Early Seg)as Before.
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YB,YU in*;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia. }
intros[((hp&q&P&S&Tr&Size) &Low&High)|(hp&q&P&S&Tr&Size&Pos)];
destruct(Keep hp q P S Tr)as(Pt&St&Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.
End QbMz.

Module QbN0.
Import QT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qjg QbMc QbMy Qb8l QOu QbMb QvS QbMz QbMu Qar QY QrP QZ QaC QQ Qvw Qa8 QmF Qbc QsN QN Qaz Qee Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.

Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma YfyF(s t:state 64 F)(kb:word 64):
mapped s ->G s ->w2n pl+64<=w2n bs ->FLOOKUP(globals head)Yee=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n kb)32 ->G t.
Proof.
intros M Before PL KH Lo Hi BeforeLog L O BA Low Glo D B W.
pose proof Before as(Pair& (Warm&Fields) &Early).
pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp&os&fs&ws&H&A&Max&BT&TF&FM&MF&FH&_).
split.
- refine(Yf4K s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 32
M Pair RM Low ltac:(lia)L ltac:(lia)ltac:(left;lia)_ Glo D B W).
exists(n2w 88),(w2n bs+80-88);split;[left;left;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Yrj s t msg ltac:(lia));[intros a[Start Limit];apply W;lia|exact Warm].
*apply(YhD s t tx Fields);intros spec I;pose proof(YCe spec I).
unfold Yj;apply W;rewrite Yq by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[_[_[_[[_ Key]_]]]]];try rewrite Yq by lia;try lia.
specialize(Key kb KH);lia.
Qed.


 
Lemma YfyG(x y:state 64 F)prior kbuf address lo items(kb:word 64):
let builder:=BuilderKeyBuffer buf in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped x ->G x ->R x ->FLOOKUP(globals head)Yee=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n Yz ->memory y a=memory x a) \/
YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52) ->
G y/\R y/\
(forall addr,YeS x bs addr ->YeS y bs addr) /\
forall ws cache,YbF x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YbF y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder R M Gx Rx KH K88 Kpl Order PL Gap After O BA Low Gl D B Foot.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(W:forall a,w2n a+8<=w2n Yz ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
assert(Base:G y/\R y).
{ destruct Foot as[H|[H|H]];split.
- exact(YNf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M
(conj Gl(conj D(conj B H)))Gx).
- exact(YyO x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After
(conj Gl(conj D(conj B H)))Rx).
- exact(YfyF x y kb M Gx PL KH K88 ltac:(lia)Before ltac:(lia)O BA Low Gl D B H).
- exact(YfyD x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb K88 ltac:(lia)
Before After Gl D B H Rx).
- exact(YXt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M Gx PL BL Gap ltac:(lia)O BA Low Gl D B H).
- exact(YEa x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After Gl D B H Rx). }
split;[exact(proj1 Base)|split;[exact(proj2 Base)|split]].
- intros addr;exact(YfyE x y bs pl rows n bo arr tx log builder msg fence first addr kb
(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
K88 ltac:(lia)Order Gl D B W).
- intros ws cache C;exact(Yfag x y ws cache kb bs pl rows n bo arr tx log builder msg fence first C K88 ltac:(lia)Order Gl D B W).
Qed.
End Getter.
End QbN0.

Module QbN1.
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
Import QaA Qb8m Qb8D Qbd QRS Qadb QcF QY QT QU QrX QpK QQ Qb9 Qadc Qoh QIw Qb8A Qbj QaI QaR QN Qaq Qas Qnw QaQ QuD Qad Qa5 Qbt QaW Qcp.
Open Scope N_scope.

Local Abbreviation setter:= (Yh guestFn_htab_set).

Local Opaque evaluate Yi guestAst.

 
Definition warm_binding {F}(s:state 64 F)msg r:Prop:=
Yj s msg 152=Word(Yx r) \/Yj s msg 160=Word(Yx r).

Lemma YfyH {F}(s:state 64 F)msg r:
warm_binding s msg r ->
exists spec,List.In spec message_access_rows/\Yj s msg(record_offset spec)=Word(Yx r).
Proof.
intros[A|K].
- exists(Build_record_table 152 20 24 4);split;[now left|exact A].
- exists(Build_record_table 160 52 56 4);split;[right;now left|exact K].
Qed.

 
Import Ql2 QFp.

Definition YfyI r hp key:=
YJF(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) \/
YoP(Yx r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))(YcZ(table_arrays_at r))(table_stride r)key(Yau r).

Theorem YfyJ {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->Y7 s bs tx msg fence first owns ->
warm_binding s msg r ->YaP s hp r ->Yo s hp ->
YfyI r hp key ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
Yf4L s t tx hp/\exists top,Yo t top/\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M(h0&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
Slot Row H Q ArgD Key Val Run.
pose proof(Yc0 s hp h0 H Ptr)as E;subst h0.
destruct(YfyH s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybl s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya7 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(Ykj s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
assert(Mutable:Yf4L s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(YWa off I)as(specQ&InSpec&Mut&E);subst off.
destruct(Ybl s tx tx_rows fresh specQ Tx InSpec)as(preR&row&postR&Parts& (Sq&_)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(Ya7 s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:Yx r<>Yx q)by(intro Bad;exact(Yf2T(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(Yfg _ _)Peer b len Seg)Cell). }
rewrite Eq in Gr,ND.
destruct(YoS s t hp ret M H A Max Run)as(_&top&P&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Next:exists arrays,YcY t top owns(front++YdA r arrays::post) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ assert(Cases:YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order)).
{ destruct Q as[Regular|Resident].
- exact(YdGB s t hp r key(Word value)ret Row H A Max Regular M ArgD Key Val Run).
- exact(YeKh s t hp r key value ret Row H A Max Resident M ArgD Key Val Run). }
destruct Cases
as[Same|(ns&ord&stop&Ps&_&Grown)].
- exists(table_arrays_at r);replace(YdA r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(YqI _ _ _ _ Same(proj1 Span))as New.
exact(YdFn s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(Yc0 t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(YdFp s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays&Group&W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(YBU s t ret M Run)as Gl.
exists top,old,fresh,(pre++YdA r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YTY t msg _ pre r post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*
replace((old++fresh)++(pre++YdA r arrays::post))with(front++YdA r arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem YfyK {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->Y7 s bs tx msg fence first owns ->
warm_binding s msg r ->YaP s hp r ->Yo s hp ->
YJF(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
Yf4L s t tx hp/\exists top,Yo t top/\w2n hp<=w2n top.
Proof.
intros B T F0 M Tables Slot Row H Q ArgD Key Val Run.
exact(YfyJ s t bs tx msg fence first r hp key value ret owns B T F0 M Tables Slot Row H
(or_introl Q)ArgD Key Val Run).
Qed.
End QbN1.

Module QbN2.
Import Qb84 Qb83 Qb82 Qan.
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
Import QaA QbA Qb8l QvS QbN1 Qbd QbR Qar QcF QY QT Qa3 QU QbG QrX QZ QQ QmF QwK Qbb Qbs Qb9 Qbz Qoh Qb8A Qbj QaI QN Qaq Qas Qy6 QuD QfP Qad Qa5 Qee Qbt QaW Qcp Qcj QIP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YfyL {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp key value ret:
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
warm_binding s msg r ->YaP s hp r ->Yo s hp ->
YJF(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)BL DirLo IxLo TxLo Slot Tr Hs Q T K V Run.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(YfyK s t bs tx msg fence first r hp key value ret owns BsO TxO FenceO M(proj1 Pair)Slot Tr Hs Q T K V Run)
as(Post&Words&_&top&Hst&Grow).
pose proof Pair as((h0&old&fresh&warm&Ptr&A&Lim&BsTx&TxEnd&FM&MF&FH&Bs&Ts&L1&L2&L3&GrL&ND&Bounds) &Cat&P&h&st&H&Nx&Rst&Upper).
assert(h0=hp)by exact(Yc0 s hp h0 Hs Ptr);subst h0.
pose proof(w2n_lt hp)as Hdim.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Names:forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)).
{ intros flag;exact(YbG(Yag flag)_(Ybx _ 10)(Yh guestFn_htab_set)ltac:(destruct flag;vm_compute;reflexivity)s t _(proj1 M)Run). }
pose proof(YbG(strlit "bal_accounts")_(Ybx _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run)as Ac.
pose proof(Ykj s t hp r key value ret(proj1 Tr)Hs Lim M T K V Run)as Keep.
assert(Ir:List.In r warm).
{ destruct(YfyH s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybl s msg _ _ spec L3 Member)as(pre&item&post&Eq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(I:List.In item warm)by(rewrite Eq;apply in_elt).
assert(item=r)by exact(Ya7 s hp hp item r(proj1(proj1 GrL item(in_or_app _ _ _(or_intror I))))(proj1 Tr)(eq_sym Di)).
congruence. }
assert(Early:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a).
{ pose proof(YH8 s msg warm L3(proj1 Warm0)(proj2 Warm0)r Ir)as Low.
pose proof(Bounds bs 80 BsO).
intros a L U;apply(Keep bs(w2n fence-w2n bs)a);try lia;[|unfold YB;lia].
apply(proj1(Yfg(fun b len=>b=bs/\len=w2n fence-w2n bs)r));[|split;reflexivity].
intros b len c k0[-> ->]Seg;pose proof(Yre s hp r c k0(proj1 Tr)Seg);unfold YU;lia. }
assert(Ready:forall q,List.In q(old++fresh) ->Ybe s hp q)
by(intros q I;exact(proj1(proj1 GrL q(in_or_app _ _ _(or_introl I))))).
assert(Bt:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(lia));[|exact(conj Dom(fun a=>Words bs 80 a BsO))|exact L1].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[|exact(conj Dom(fun a=>Words tx 72 a TxO))|exact L2].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Peers:forall q,List.In q(old++fresh) ->forall b len a,YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q I b len a Seg C.
pose proof(Yf2T _ _ q r ND I Ir)as Ne.
pose proof(proj2 GrL r q(in_or_app _ _ _(or_intror Ir))(in_or_app _ _ _(or_introl I)) (not_eq_sym Ne))as Peer.
destruct(Ready q I)as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(Yfg _ _)Peer b len Seg)C). }
split.
2:{ split.
+split.
*apply(Yrj s t msg ltac:(lia));[|exact Warm0].
intros x CellX;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YB in*;lia].
*apply(YhD s t tx Fields).
intros q J;pose proof(Yf1d q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YB;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as Ppl.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf28 head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
}
split;[exact Post|split].
- exact(Yf4H s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst Grow ltac:(lia)BsTx Ac(Names false)Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready Peers).
- assert(h=hp)by(unfold Yo in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:YaB t top st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes st)_ Live Grow W eq_refl Dom Be).
intros b len a Seg C;destruct(Yda s hp st b len(conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold YB in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya7 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
assert(Rv:forall q,List.In q(old++fresh) ->Ybe t top q).
{ intros q I;exact(proj1(proj1(YkD s t hp top owns(old++fresh)
(YAR s hp owns _ _(fun x J=>in_or_app _ _ _(or_introl J))GrL)
Grow Dom Be(fun x b len a J=>Peers x J b len a))q I)). }
assert(old'=old)by(apply(Ysz t hp' top bs _ old' old B' Bt);intros q I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(Ysz t hp' top tx _ fresh' fresh T' Tt);intros q I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End QbN2.

Module QbN3.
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
Import QaA Qb8i Qb8m QbN1 QY QT Qa3 QU QsF QrX QrP QaC QkU QQ Qg7 Qb8A QN Qaq Qas QuD Qad Qa5 Qcp.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Lemma YfyM {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(Yh guestFn_htab_set,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbG _ _(@YmP F key) (Yh guestFn_htab_set)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.


Lemma YfyN {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:
mapped s ->w2n log+YJ<=w2n tx ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
warm_binding s msg r ->YaP s hp r ->Yo s hp ->
YfyI r hp key ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf43 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YF5(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(YfyJ s t bs tx msg fence first r hp key value ret O BsR TxR MsgR M Tables Slot Tr H Q T K V Run)
as(Own&Keep&Mutable&stop&Ptr&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf44 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc0 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yc0 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf4M s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+exact(Yf2P t stop _ O _(fun b len Own=>or_introl Own)Gr).
+intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(YfyM s t _(proj1 M)Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YJ a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.

Lemma YfyO {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:
mapped s ->w2n log+YJ<=w2n tx ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
warm_binding s msg r ->YaP s hp r ->Yo s hp ->
YJF(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
exact(YfyN s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret
M After Rows Slot Tr H(or_introl Q)T K V Run).
Qed.
End QbN3.

Module QbN4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qbd QY QT QU QOs QaH Qd5 QQ QsN Qb9 Qb8A QaI QN Qas Qbt Qaik Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YfyP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm r key value ret:
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r warm ->YeS s bs addr ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeS t bs addr.
Proof.
intros Lay I Key M T K V Run.
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&Block&_&_&Gr&ND&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,warm;exact Lay).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(proj1 Gr r Ir)as(R&Apart).
assert(Peer:forall q,YaP s hp q ->Yan s bs 72(Yx q) ->Yav(YZ q)r).
{ intros q Row Slot.
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;now left).
destruct(Ybl s bs _ old YaF Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Io:List.In actual(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;now left).
assert(q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Gr actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yx actual))in Cell;congruence).
subst q;apply(proj2 Gr r actual Ir Ia);intro Eq;exact(Yf2T _ _ _ _ ND Io I(eq_sym Eq)). }
destruct Key as[(Idx&Lo&Hi)|Heap].
- left;split;[|auto].
exact(YdcG s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret RM Idx H R Apart Peer M T K V Run).
- right;exact(YdcJ s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret RM Heap H R Apart Peer M T K V Run).
Qed.
End QbN4.

Module QbN5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qeb QgG Qbd QY QU QZ QOs QaH QQ Qa8 Qbc QsN Qgr Qac Qb9 QaI QN Qaq Qas Qaz QaQ Qad Qbt QWF QaW QeP Qcp.
Open Scope N_scope.


Local Opaque evaluate Yi.

 
Lemma YfyQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdH s t(w2n(YE bs))52 ->
YeS s bs addr ->YeS t bs addr.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)
(Lo&End)Gl Dom Byte W.
assert(Keep:forall hp q,Yo s hp ->Yan s bs 72(Yx q) ->YaP s hp q ->
Yo t hp/\Yan t bs 72(Yx q) /\YaP t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready&Away).
assert(q=actual)by(apply(Ya7 s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yj s bs 72=Word(Yx actual))in Cell;congruence).
subst q;split;[unfold Yo;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite W;[exact(proj2 Slot)|]].
left;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- apply(Yep s t hp actual Row Dom Byte).
intros b len a Seg[L U].
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YU in Away;apply W;lia. }
intros[((hp&q&P&S&Tr&Size) &Low&High)|(hp&q&P&S&Tr&Size&Pos)];
destruct(Keep hp q P S Tr)as(Pt&St&Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.

Lemma YfyR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YeS s bs addr ->mapped s ->Ya s(strlit "k")key ->
evaluate(YdX 24 "k",s)=(None,t) ->YeS t bs addr.
Proof.
intros G C M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct C as[(Linked&Lo&Hi)|C].
- left;split;[|auto].
exact(Y6q s t bs pl rows n bo arr tx log builder msg fence first row "k" key G Linked Member M Key Run).
- right.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t(record_offset row) "k" tx(Yx item)key(proj1 M)TG Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
apply(YDD fin t _ _ Exit).
exact(YdcK en fin bs pl rows n bo arr tx log builder msg fence first addr row _ key(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YDD s en _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End QbN5.

Module QbN6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA Qbg QaB Ql7 QcM QGb QZ6 Qjg QY QT QU Qbf QdI Qbh QMt Qr2 Qd5 QQ QcI Qa8 QgD Qbc Qaw Qab QbD Qac Qag Q5k Q0d QN Qaq Qas Qaz QaQ Qad Qam QaW Qcp Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Lemma YfyS {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
YbF s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YbF t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq D B;refine(YxQ ws row kb bs pl rows n bo arr tx log builder msg fence first s t _ _ D B _).
- intros k _;now rewrite(f_equal snd Eq:globals t=globals s).
- now rewrite(f_equal snd Eq:globals t=globals s).
- intros q _;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Y2t {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
YdH x y(w2n(YE bs))52 ->
YbF y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h&H&A&Cap&Low&Ready) &Clear&Gap&hp&old&fresh&warm&Layout&Sep)
(Lo&Hi)G D B W.
split.
- exists h;split;[unfold Yo;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(Yis x y h h ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a R C;specialize(Clear b len R);unfold YB,YU in*;apply W;lia.
- split;[exact Clear|split;[exact Gap|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Lim&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
assert(Py:Yo y hp)by(unfold Yo;rewrite G;exact P).
refine(YqN x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout
Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YB in C;try lia.
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away;unfold YU in Away;lia.
Qed.

Lemma YfyT {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first buf:
YbF s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
mapped s ->Ya s(strlit "k")buf ->evaluate(YdX 40 "k",s)=(None,t) ->
YbF t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix(hp&item&Ptr&Slot&Row&Size&Older)M K Run.
pose proof Prefix as(_&_&_&h&old&fresh&warm& (H&Al&Limit&_&_&_&_&_&_&TG&_) &_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Yk9 s t 40 "k" tx(Yx item)buf(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx 40=Word(Yx item))
by(change(Yj(Yl en)tx 40=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
refine(YcK fin t ws row kb bs pl rows n bo arr tx log builder msg fence first Exit _).
refine(Yfww en fin ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 40 52 56 8)item hp buf(n2w 1)ret
(YcK s en ws row kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Member Field(Yh3 s en hp item Entry Row)Pe Al Limit _ Me T Key V Body).
left;left;rewrite Size;lia.
Qed.
Theorem YfyU {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
YbF s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
YbF t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
pose proof Prefix as(_&_&_&hp&_&_&_& (Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YfyS s t ws row kb bs pl rows n bo arr tx log builder msg fence first Data D B Prefix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YfyS s en ws row kb bs pl rows n bo arr tx log builder msg fence first Before De Be Prefix)as Pre.
assert(Ce:YfO en tx buf)by(apply(Yw8 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(Y2t entry z ws row kb bs pl rows n bo arr tx log builder msg fence first(YcK en entry ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)
(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfO entry tx buf)by(exact(Yw8 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbj entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfO u tx buf)by(exact(Yw8 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YfyT u mid ws row kb bs pl rows n bo arr tx log builder msg fence first buf(YcK z u ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Ck)Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YfyS mid t ws row kb bs pl rows n bo arr tx log builder msg fence first All D B Imid).
Qed.
End QbN6.

Module QbN7.
Import Qzw.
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
Import list.
Import QbMc QbMb QvS Qqp QDI QbMu QbN2 QbN3 Qar QBM QhE Qb8 QY QT QBn Qun QdI FirstDirectRows Qvz QB8 QrP Qap QaC QFG QQ Qa8 QgD Qaw QaD Qac Qbz QaI QN Qas Qaz Qby QFg QaQ QuD Qa5 Qay.
Import QbN4 QbN5 Q47 QsN Qjg Ql7 QGb QbN6 Qoh Qaq QaA Qbs.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Lemma YfyV {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeT c fl ev a b ->Ybg c ev msg ->Yaj bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory c ptr) /\
G t/\R t/\
(forall addr,YeS c bs addr ->YeS t bs addr) /\
forall ws cache kb,YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YbF t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDP in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YEU c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjp c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhH c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHm c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD3 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yit c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbC _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeYy x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8t x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)
by exact(YhH z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YTG e hp fl ev msg old fresh warm a b _ Wm Gr(Yit z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YXt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(YcN z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YEa c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(Yj e msg 160=Word(Yx b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Q:YJF(Yx b)(array_order(table_arrays_at b))(YcZ(table_arrays_at b))
(YE bs)hp(Yau b)).
{ destruct WarmOrder as(A&B).
unfold Yaa in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Yaa(memory e)msg 152)+88<=w2n(Yx b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
split.
{ intros ptr Lo Hi.
change(memory(Yl(YcQ c u1(strlit "k")))ptr=memory c ptr);rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybq;do 5 right;auto. }
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
change(memory u2 ptr=memory c ptr).
rewrite(Ykj e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top
(proj1(Yfg _ _)Sep _ _ Own)ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia)).
apply U1;left;lia. }
split.
- apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 _ Final).
exact(YfyL head e u2 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first b hp _ _ v2 Me Ge
Before Low ltac:(lia)ltac:(lia) (or_intror Field)Tb2 Hp Q T K V Run2).
- split;[|split].
+apply(YcN u2 _ bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Final).
exact(YfyO e u2 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp _ _ v2 Me After Rentry
(or_intror Field)Tb2 Hp Q T K V Run2).
+intros addr Key.
pose proof(YfyQ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yif c c1 bs addr eq_refl Key))as Kz.
apply(Yif u2 _ bs addr Final).
exact(YfyP e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2
Layout ltac:(rewrite Warm;right;now left) (Yif z1 e bs addr eq_refl Kz)Me T K V Run2).
+intros ws cache kb Prefix.
pose proof(Y2t c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Order G1 D1 B1 U1)as Cz.
apply(YcK u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final).
exact(Yfww e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)b hp _ _ v2
(YcK z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)
(or_intror(or_introl eq_refl))Field Tb2 Hp Al Lim Q Me T K V Run2).
Qed.
End QbN7.

Module QbN8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QGb Qjg QOu QvS QbHi Qqp QbMx QbN0 QbHj QDI QbHk QbN7 Qar QT Qa3 Qun Qvz QAT QrP QZ Qap Qh3 QaC QeA QdH QQ Qa8 Qbc QsN Q47 Qab Qii Qao QJ Qac QN Qa2 Qaz Qby Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfyW {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
lreach(Yh guestFn_op_sload)h site x ->YN site f args ->YG2 f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
G x ->R x ->
FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\G y/\R y/\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory y ptr=memory x ptr) /\
(forall addr,YeS x bs addr ->YeS y bs addr) /\
forall ws cache,YbF x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YbF y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YG2 in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YwC)as ->.
pose proof(YZp h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiI h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
destruct(YfyV head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v Mx Fr Ex Sx(Yit x c fl ev a' b' eq_refl Car)L
Order PL Gap After O BA Low(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run)
as(Warm&Gy&Ry&Key&Cache).
split.
- exact(eq_trans(YbG(strlit "ev")_(Ybx _ 8)_ warm_ev c y _ C Run)Ex).
- split;[exact Gy|split;[exact Ry|split;[intros ptr Lp Up;exact(Warm ptr ltac:(lia)Up)|split]]].
+intros addr K;exact(Key addr(Yif x c bs addr eq_refl K)).
+intros ws cache K;exact(Cache ws cache kb(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl K)). }
assert(Foot:globals y=globals x/\
((forall u,w2n u+8<=w2n Yz ->memory y u=memory x u) \/
YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YW0 x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YwS guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
destruct(YLw c y v(YE bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En QAT.charge_lookup)as ->.
destruct(YJV c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yz)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W);split;[now rewrite Gl|].
destruct(YfyG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B W)as(Gy&Ry&Rest).
split;[exact Gy|split;[exact Ry|split;[|exact Rest]]].
intros ptr Lp Up.
destruct W as[Heap|[Key|Block]].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
apply Heap;lia.
- apply Key;right;lia.
- apply Block;left;lia.
Qed.

Theorem YfyX {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->
Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
G h ->R h ->YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->
G x/\R x/\YbF x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
(forall addr,YeS h bs addr ->YeS x bs addr) /\site=YfyA/\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch At Here.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u/\R u/\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
YbF u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
forall addr,YeS h bs addr ->YeS u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(E&Gu&Ru&Sl&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(YcN u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[exact(YcK u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yif u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(exact(conj Ev(conj Gh(conj Rh(conj(fun _ _ _=>eq_refl)(conj Ch(fun addr A=>A))))))).
assert(Calls:YlC(Yh guestFn_op_sload)h P YG2).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E&Gu&Ru&Sl&Cu&K).
destruct(YfyW head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b q f argv bdy ls rt v M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low
Visit Call Allowed En Run E(All q u Visit)Gu Ru)as(Ez&Gz&Rz&Wz&Kz&Cz).
apply(Move z(Yl z)eq_refl);split;[exact Ez|split;[exact Gz|split;[exact Rz|split]]].
- intros ptr Lp Up;rewrite(Wz ptr Lp Up);exact(Sl ptr Lp Up).
- exact(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))). }
destruct(YfyB h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Calls At Here)as(End&Shape).
destruct(Move(Yl x)x eq_refl End)as(_&Gx&Rx&Sl&Cx&Kx).
exact(conj Gx(conj Rx(conj Cx(conj Kx(conj Shape Sl))))).
Qed.
End QbN8.

Module QbN9.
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
Import list.
Import Qzw Q0R QbMx QbEi QdZ QY QT QU Qzu QAT QZ Qap QlI QQ QjV Qao QJ Qjh QN Qa2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YfyY {F}(h x:state 64 F)ev cm target kb:
mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sload)h YfyA x ->
Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(Ytu ev Fr)as(End&Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sload body]in L.
apply YgU in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeXg h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1&D1&B1&C1&M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
apply YlP in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
destruct(YeXi x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3&D3&B3&C3&L3&M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yj x3 ev 112=Word cm).
{ unfold Yj;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite M1;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yj x3 cm 32=Word target).
{ assert(A:w2n(cm+n2w 32)%w=w2n cm+32)by(rewrite Yq by lia;reflexivity).
unfold Yj;rewrite M3 by(rewrite A;lia);change(memory z1(cm+n2w 32)%w=Word target).
rewrite M1;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite A,Off in E by lia;lia]. }
apply YlP in L;destruct L as[[E0 _]|(v4&Val&_&L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(Yfau x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YHy=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _=>
rewrite(YiH(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.

Lemma YfyZ {F}(x:state 64 F)target args p ls rt:
code x=Yi ->Ya x(strlit "target")target ->
YN YfyA(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
p=Yfv/\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T[_<-] (vs&A&L&_).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold Ya in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(Yfv,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|unfold Ya;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End QbN9.

Module QbNA.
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
Import Qjg Qb9C QLV QaC QaI Qaq Qas.
Open Scope N_scope.

 
Definition Ygx bs pl bo tx log msg(fence:word 64)L item:=
Yav(fun b len=>
(b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/(b=log/\len=YJ) \/
(b=log/\len=w2n fence-w2n log) \/(b=pl/\len=64) \/(b=bo/\len=72) \/
exists r,List.In r L/\YZ r b len)item.

Lemma Yfya {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L ws item kb:
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygx bs pl bo tx log msg fence L item ->
Yav(Yf5R s bs pl rows n bo arr tx log builder msg fence first L)item.
Proof.
intros(_&_&_&hp&old&fresh&warm&Lay&Sep)Gap b len c k I Seg.
destruct I as[[A|[A|[A|[A|(r& (hq&o2&f2&w2&Lay2&Ext&I) &Sg)]]]]|[A|[A|A]]];
try solve[apply(Gap b len c k);[tauto|exact Seg]].
apply in_app_or in I as[Inner|I].
{ apply(Gap b len c k);[do 7 right;exists r;auto|exact Seg]. }
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&Gr&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybe s hp x)by(intros x J;exact(proj1(proj1 Gr x J))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybe s hq x)by(intros x J;exact(proj1(proj1 Gr2 x J))).
assert(Eo:o2=old)by(apply(Yx7 s bs _ hq hp o2 old Bo Bl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact J).
assert(Ef:f2=fresh)by(apply(Yx7 s tx _ hq hp f2 fresh To Tl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact J).
assert(Ew:w2=warm)by(apply(Yx7 s msg _ hq hp w2 warm Wo Wl);intros x J;[apply RdB|apply RdA];apply in_or_app;right;exact J).
subst o2 f2 w2.
pose proof(Sep r I c k b len(or_intror Seg)Sg)as Away.
unfold YU in*;tauto.
Qed.
End QbNA.

Module QbNB.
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
Import QaA Qb8i QbMU Qb8x QvS Qb8m QbMW QbMY Qar QY QT Qa3 QU Qno QsF QrX QrP QaC QkU QQ QsN Qg7 Qac Qb8A QN Qaq Qas QKw Qb9g Qad Qcp Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yfyb {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(Yh guestFn_record_pre_state_read,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbG _ _(@YmP F key) (Yh guestFn_record_pre_state_read)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.

Theorem Yfyc {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YJ<=w2n tx ->YeS s bs key ->
G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory s ptr) /\G t/\R t.
Proof.
intros builder G R M After Ready Before Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf43 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YF5(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YfxP s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YoQ s t bs tab result(proj1 M)Bsg Slot Run)
as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(Yh3 s en h r Entry Row)Q)). }
destruct(YfxJ en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me
(YuN s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (YfxD en O tab key TargetE)T Key V Body)as(Final&Protected&_).
pose proof(YuN fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
split.
{ intros ptr Lp Up;apply(Keep(n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold Ybq;do 5 right;auto.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
split;[exact(YfxQ head s t bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first key result M Before Ready ltac:(unfold Ya;exact K)Run)|].
destruct(Yf8L(Yh guestFn_record_pre_state_read)s t hp(Some(panSem.Return result))ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf5A s t bs tx msg fence first O hp result Tables M Run H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf44 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc0 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yc0 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf4M s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf2P t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yfyb s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YJ a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QbNB.

Module QbNC.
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
Import Qeb QaA QgG Qb2 Qb8i QbMU QbMV Qb8x QvS Qb8m QbMW Qqp QbMY Qar QY Qa3 QU QsF QrX QrP QaC QkU QQ Qa8 Qg7 Qac Qb9 Qb8A QN Qaq Qas Qaz QKw QaQ Qb9g Qbt QaW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Yfyd {F}(head s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab(owns:word 64->N->Prop):
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Yj s tx 24=Word tab ->owns(YE bs)64 ->Yaj bs tx ->
YfxC s owns tab(YE bs).
Proof.
intros G D O(_&Gap)h r P Eq Ready.
pose proof(proj1 G)as(_& (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&_) &_).
pose proof(Yc0 s hp h H P)as E;subst h.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx _ _ spec Tx Member)as(pre&target&post&Parts& ((_&Slot) &Size&_)).
change(Yj s tx 24=Word(Yx target))in Slot.
assert(I:List.In target(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(target=r)by(apply(Ya7 s hp hp target r(proj1(proj1 Group target I))Ready);congruence).
subst target;right;split.
- apply(Strong r I);right;exists 24;split;[cbn;tauto|exact Slot].
- change(Yau r=52)in Size;rewrite Size.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
split;[exact Fit|intros a(j&Jj& ->)].
exists(YE bs),64;split;[exact O|].
unfold YB;rewrite(Yns(YE bs)52 j Fit Jj).
assert(Al:aligned 3(YE bs))by(apply aligned_align);apply aligned_w2n in Al;change(w2n(YE bs)mod 8=0)in Al.
pose proof(N.div_mod(w2n(YE bs))8 ltac:(discriminate));lia.
Qed.

Lemma Yfye {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(YdX 24 "k",s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbG _ _(@YmP F key) (YdX 24 "k")
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.

Theorem Yfyf {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YJ<=w2n tx ->Yaj bs tx ->
G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(YdX 24 "k",s)=(None,t) ->
G t/\R t.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf43 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YF5(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybl s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yx item).
set(key:=YE bs).
destruct(Yk9 s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YfxH en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
split.
- apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp fin t Exit).
exact(YfxL head en fin bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first
tab key(n2w 1)ret Me Pre Mark(Yfyd head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE(or_introl(or_introl Reg))Order)T Key V Body).
- assert(Q:YfxC en O tab key).
{ exact(Yfyd head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(YfxJ en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me
(YuN s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final&Protected&_).
pose proof(YuN fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
destruct(Yf8L(YdX 24 "k")s t hp None ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf59 s t bs tx msg fence first O hp spec "k" key Tables Member M K Run
(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf44 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc0 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yc0 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf4M s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf2P t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yfye s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YJ a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QbNC.

Module QbND.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QgG Ql7 QcM QGb Qjg QbMU QbMV QvS QbMW Qqp QbNC QbMY Qar QY QT Qah QU Qno Qax QQ Qa8 QsN Qac QN Qas Qnw Qm1 Qaz QaQ Qad Qbt QaW Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example setter_ws:keeps_key(strlit "ws")Ynj(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yfyg {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first tab key value ret:
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YfxH s bs tx tab ->YfxC s(Ymo ws item bs pl rows n bo arr tx log builder fence first)tab key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Slot Q M T K V Run.
pose proof(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YfxJ s t bs tx msg fence first tab key value ret O BsR TxR MsgR M Tables Slot Q T K V Run)as(Post&Keep&_).
pose proof Tables as(hp&_&_&_&H&Al&Lim&_).
destruct(YoS s t hp ret M H Al Lim Run)as(_&stop&Ptr&_&Grow&Cap).
destruct P as((h&Old&_&_&Low&C) &A&Gap&_).
refine(YO2 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yo in Old,H;rewrite H in Old;injection Old as<-.
destruct Post as(h' &_&_&_&Hp&Align&_).
unfold Yo in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yis s t hp stop ws item C Grow _ D B _).
- exact(Yap _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.

Lemma Yfyh {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp ws cache kb:
let builder:=BuilderKeyBuffer buf in
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s ->
YbF s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->mapped s ->Ya s(strlit "k")(YE bs) ->
evaluate(YdX 24 "k",s)=(None,t) ->
YbF t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder Before Prefix Order M K Run.
pose proof(proj1(proj1 Before))as Tables.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybl s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yx item).
set(key:=YE bs).
destruct(Yk9 s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YfxH en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
apply(YcK fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
refine(Yfyg en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret
(YcK s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Mark _ Me T Key V Body).
refine(Yfyd head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE _ Order).
left;now left.
Qed.

Lemma Yfyi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb key result:
YbF s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeS s bs key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
YbF t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix Ready M K Run.
pose proof(YEF s ws cache kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YfxP s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YoQ s t bs tab result(proj1 M)Bsg Slot Run)
as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(Yh3 s en h r Entry Row)Q)). }
apply(YcK fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(Yfyg en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret
(YcK s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)
(or_introl SlotE) (YfxD en _ tab key TargetE)Me T Key V Body).
Qed.
End QbND.

Module QbNE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbEh QY QT Qa3 FirstDirectRows Qvz QZ QbF Qap QFs QaF Qh3 QdH QQ Qa8 Qg7 Qcg QJ QN Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(YFd k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yfyj {F}(x z:state 64 F)ev rec floor:
YH ev ->floor<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,floor<=w2n addr ->memory z addr=memory x addr) ->
Ya3 x ev rec ->Ya3 z ev rec.
Proof.
intros(_&Roof&_)Gap Gk Mem(V&C&B&Stack).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj z ev i=Yj x ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold Ybh in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.

Lemma Yfyk {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec a b args p ls rt v:
mapped x ->YH ev ->Ya3 x ev rec ->
Ydb x bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
QJ.entry_call x(strlit "warm_storage_key")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ya3 z ev rec.
Proof.
intros M Fr Live(R&_&Links)K Order En Body.
pose proof(proj1 M)as C.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YwC)as ->.
refine(Yfyj x z ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros k In;exact(YbG k _(@YmP F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
- pose proof(YhH x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
exact(YfaN(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
M R' (proj1 Live)Fr Links K Order Body).
Qed.
End QbNE.

Module QpW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QcW Qbp Qah QbX Qf4 Qak QY Qhz Qe2 Qam Qao Qbh Qa8 QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9.

Import Qoy QdB Qkf Qeo QxW QV9 QcZ Qk4 QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 Q5f Qkm Qu1 QVx QeN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QkM QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50 QbD8.
Import Qiw Qd8 Qav QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qaw Qjd Qel Qbg Qbw QQ QbD6 QbCx QbAJ QyK Qay Qhw Qm6 Qa2 Qbq Qag QJs Qj8 QgA Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QZ QbM QeF Qab Qaa QD8 Qng QUX QtM Qb3.
Import SourceSemantics.
Import QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QeN QaE QbDF QbDJ QbDL Q0y Qkl Qx7 Qbz Qro QbDK QaG QFZ Qa62 Qa3 Qbn QcA Qe2 Qpm QbDI Qrj QqM Q0Z QJs Qbh Qj8 QaB Qyx Qd8 Qav QbM QyK QjE Qk5 Qon QhY Qkd Qbg Qe8 Qkw Qx6 Qi7 QbU QeF Qbw QaK Qbc QhP Qo2 Qh2 Qa2 Q7S QDW QaN QoU.

Import QbDM QeN QbDC QkM.

Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs Qwe Qe8 QbDO QjP Qbh QDx Qd8 QqH QJs Qfb QbDL Qpm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Yfyl {F}(s t o:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(forall i,List.In i Yjv ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
Ydw o s ev rec ->Ydw o t ev rec.
Proof.
intros Fe Gap Gl Keep(Sx&Os).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcD s ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a).
{ intros a A;apply Keep;intros i I E;subst a.
assert(Ii:i<=216)by(cbn in I;intuition lia).
destruct A as[A|[A|(j&J&E)]];[rewrite Off in A by lia;lia|rewrite Off in A by lia;lia|].
apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in J;intuition lia);cbn in I,J;intuition lia. }
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(YfYM s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.

Lemma Yfym {F}(s t o:state 64 F)ev rec a e:
Yvn Yjv a e=true ->YH ev ->w2n rec+104<=w2n ev ->
Ydw o s ev rec ->evaluate(panLang.Store a e,s)=(None,t) ->Ydw o t ev rec.
Proof.
intros Safe Fe Gap Bs Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAb _ _ _ s ev dst v Safe(proj1(proj1(proj1 Bs)))A V)as(i&scalar&In& -> & ->).
exact(Yfyl s t o ev rec Fe Gap(proj2(Ybj _ _ _ _ Run))
(fun addr Away=>proj2(proj2(YbH _ _ _ _ _ _ A V Run))addr(Away i In))Bs).
Qed.

Lemma Yfyn {F}(s t o:state 64 F)ev rec:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Ydw o s ev rec ->evaluate(Ypu,s)=(None,t) ->Ydw o t ev rec.
Proof.
intros M Fr Gap Bs Run;pose proof(proj1(proj1(proj1 Bs)))as Ev.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbG k _(Ybx k 3)(Ypu)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(Yfyl s t o ev rec Fr Gap Gl);[|exact Bs].
rewrite evaluate_eqn in Run;cbn[Ypu evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycf s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay5 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybp entry ev 64)(Ybp entry ev 72)(Ybp entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[Yjv List.In];auto 8.
Qed.

Lemma Yfyo {F}(s t o:state 64 F)ev rec r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Ydw o s ev rec ->evaluate(YIG,s)=(r,t) ->YaW r ->Ydw o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>Ydw o x ev rec).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _ B;exact(Yrf o x y ev rec E B)).
assert(Calls:forall site f args,YcH f=true ->YN site f args ->YcE YIG s Q site f args)
by(intros site f args Se Here;exact(Yj7 YIG s o ev rec site f args M Fr Gap Se Here)).
exact(Yup YIG s Q Transfer _(YoW YIG s Q Transfer YcH Calls M 2)M YIG reject_push_effect s r t(reached_root _ _)Qs Run Flow).
Qed.

Lemma Yfyp {F}(s t o:state 64 F)ev rec rv:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Ydw o s ev rec ->evaluate(YPE,s)=(Some(panSem.Return rv),t) ->Ydw o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YaD(Yux 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD(Yux 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaD Ypu _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(Yfym s u o ev rec(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfym u v o ev rec(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(Yfyn v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(Yfyo w t o ev rec _(YQ _ _ _ _ Cond Mv)Fr Gap Iw Push Logic.I).
Qed.

 
Theorem Yfyq {F}(s t:state 64 F)ev rec flag:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\Ydw s t ev rec.
Proof.
intros M Fr Gap Sx Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfSa s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Ydw s u ev rec).
{ apply(Yfyl s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in*;tauto. }
pose proof(Yfyp u last s ev rec flag Mu Fr Gap Iu Branch)as Il.
apply(Yrf s last t ev rec);[|exact Il].
unfold Yy;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.

Definition rjbL {F}(o:state 64 F)ev rec(x:state 64 F):=Ydw o x ev rec/\Yad x ev/\Y8 x.

Lemma rjbL_data {F}(o x y:state 64 F)ev rec:
Yy y=Yy x ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros E(Ix&Bf&Ba);split;[exact(Yrf o x y ev rec E Ix)|split].
- exact(Yen x y ev E Bf).
- unfold Y8,YaL in*;rewrite(f_equal snd E:globals y=globals x);exact Ba.
Qed.

Lemma Yfyr {F}(s t o:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->
Ydw o s ev rec ->Ydw o t ev rec.
Proof.
intros Fe Gap Gl Kp(Sx&Os).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcD s ev rec Sx)as Rlo.
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(YfYM s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.

Lemma rjbL_write {F}(s t o:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->
rjbL o ev rec s ->rjbL o ev rec t.
Proof.
intros Fe Gap Gl Kp(Ix&Bf&Ba).
split;[exact(Yfyr s t o ev rec Fe Gap Gl Kp Ix)|split].
- apply(YiL s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
- unfold Y8,YaL in*;rewrite Gl;exact Ba.
Qed.

Lemma Yfys {F}(x z o:state 64 F)ev rec a e r:
Yvn[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->
rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaW r ->rjbL o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(rjbL_write x z o ev rec Fe Gap(proj2(Ybj _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.

Lemma YFm {F}(start x z o:state 64 F)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
rjbL o ev rec z.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
split;[split;[exact Sz|]|exact(conj Bz Az)].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcD x ev rec Sx);lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

 
Theorem Yfyt {F}(start e y o:state 64 F)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(YdK(Yh f0),e)=(r,y) ->YaW r ->
rjbL o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj3 Ypt(effect_function Ywq 5)(YdK(Yh f0))=true)
by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YAa _ e Q T _(YoW _ _ Q T Ywq _ M 5)M Ypt _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Wr Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgI Yg6 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YFm start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfys x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Lemma YMp {F}(s t o:state 64 F)ev rec stmt fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Ydw o s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->Ydw o t ev rec.
Proof.
intros Check M Fr Gap Qs Run Flow.
set(Q:=fun x=>Ydw o x ev rec).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _ B;exact(Yrf o x y ev rec E B)).
assert(Calls:forall site f args,YcH f=true ->YN site f args ->YcE stmt s Q site f args)
by(intros site f args Se Here;exact(Yj7 stmt s o ev rec site f args M Fr Gap Se Here)).
exact(Yup stmt s Q Transfer _(YoW stmt s Q Transfer YcH Calls M fuel)M stmt Check s r t(reached_root _ _)Qs Run Flow).
Qed.

 
Theorem Yfyu {F}(start e t:state 64 F)f0 ev rec ret:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL e ev rec)site f args) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->
exists en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl7 en/\
rjbL e ev rec en/\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
(flag<>ValWord(n2w 1) ->Ydw e t ev rec/\Yad t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Ykw(Yh f0))=fst(Ykw(Yot op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target Yg6[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yh f0)))QDW.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct(YfSm op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(Yfyt start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Pre Logic.I)as Ipre.
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact One|]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen&Oen) &Ben&_).
destruct(Yfyq en mid ev rec flag Men Fe Gap Sen Call Rej)as(_&Bm).
assert(Im:Ydw e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:Ydw e post ev rec).
{ apply(Yrf e mid post ev rec);[|exact Im].
unfold Yy;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(YMp post fin e ev rec QDW.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(YfSk en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_&Bmid).
assert(Bpost:YiG post ev rec).
{ apply(Ysm mid post ev rec);[|exact Bmid].
unfold Yy;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(Ysl QDW.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:Yy t=Yy fin)
by(unfold Yy;rewrite(f_equal(@memory 64 F)End:memory t=memory fin),(f_equal(@globals 64 F)End:globals t=globals fin);reflexivity).
split;[exact(Yrf e fin t ev rec Et Ifin)|exact(proj2(Ysm fin t ev rec Et Bfin))].
Qed.

Import QbDM QeN QbDC QkM.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qe8.
Local Example refund_quiet_l:evm_free YeH Ypu=true.
Proof. vm_compute;reflexivity. Qed.
 

Lemma Yfyv {F}(s t o:state 64 F)ev rec rv:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Ydw o s ev rec ->evaluate(YPE,s)=(Some(Exception evm_tag rv),t) ->Ydw o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YFx(Yux 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFx(Yux 72 "reservoir")_ u t rv(proj1(YQ _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YFx Ypu _ v t rv(proj1(YQ _ _ _ _ B(YQ _ _ _ _ A M)))refund_quiet_l End)as(w&Cond&Push).
pose proof(Yfym s u o ev rec(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfym u v o ev rec(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(Yfyn v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(Yfyo w t o ev rec _(YQ _ _ _ _ Cond Mv)Fr Gap Iw Push eq_refl).
Qed.

Lemma Yfyw {F}(x y o:state 64 F)ev rec fp sp m:
YH ev ->w2n rec+104<=w2n ev ->Y8 x ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n m ->w2n m<=w2n sp ->w2n sp<=w2n rec ->
globals y=globals x|+ (strlit "scratch_ptr",ValWord m) ->
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory y a=memory x a) ->
Ydw o x ev rec ->Ydw o y ev rec.
Proof.
intros Fr Gap Ga Fp Sp Lo Hi SpR G Keep(Sx&Ox).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Ga as(hp&fp' &sp' & (Hpg&Fpg&Spg) & (HpLo&HpHi&FpLo&FS&SpHi&_)).
rewrite Fp in Fpg;injection Fpg as<-;rewrite Sp in Spg;injection Spg as<-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(YcD x ev rec Sx)as Rlo.
assert(Ro:forall i,i<64 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hk:forall a,w2n sp<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
assert(Kev:forall i,i<=232 ->memory y(ev+n2w i)%w=memory x(ev+n2w i)%w)by(intros i I;apply Hk;rewrite Off by lia;lia).
assert(Krec:forall i,i<64 ->memory y(rec+n2w i)%w=memory x(rec+n2w i)%w)by(intros i I;apply Hk;rewrite Ro by lia;lia).
assert(Gk:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
assert(Sm:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord m)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity]. }
pose proof Sx as((E&Cur&Em&Plc) &Bk&Rc).
assert(Ev':YF y ev)by(unfold YF in*;rewrite Gk by discriminate;exact E).
assert(Cur':FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gk by discriminate;exact Cur).
split.
{ split;[split;[exact Ev'|split;[exact Cur'|split;[unfold Ybh in*;rewrite Gk by discriminate;exact Em|]]]|split].
- destruct Plc as(b&h&c&fp2&top&Bb&H&C&Size&Limit&Floor&Fit&Top&Fpp&Lo2&Order&End).
rewrite Fp in Fpp;injection Fpp as<-.
exists b,h,c,fp,m;unfold Yj in*;rewrite !Kev by lia;rewrite(Gk(strlit "frame_mem_ptr"))by discriminate;rewrite Sm.
repeat split;try assumption;try reflexivity;lia.
- destruct Bk as(base&cap&top' &B8&C232&T&TR&Side).
exists base,cap,m;unfold Yj in*;rewrite !Kev by lia;repeat split;try assumption;lia.
- destruct Rc as(e' &r' &A&C&Fe&Lr&Gr&V).
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite Cur in C;injection C as<-.
exists ev,rec;split;[exact Ev'|split;[exact Cur'|split;[exact Fe|split;[exact Lr|split;[exact Gr|]]]]].
destruct V as[V|V];[left;unfold Yj in*;rewrite Krec by lia;exact V|right;unfold Yaa in*;rewrite !Krec by lia;exact V]. }
intros a A;rewrite Hk;[exact(Ox a A)|].
destruct A as([(off&L& ->)|Hh] &_);[rewrite Ro by lia;lia|lia].
Qed.


Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs Qwe Qe8 QbDO QjP Qbh Qpm QDx Qd8.
Local Opaque Yi guestAst evaluate dispatcher.


Lemma Yfyx {F}(s t o:state 64 F)ev rec err:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y8 s ->child_arena s rec ->
Ydw o s ev rec ->
evaluate(snd YxF,s)=(Some(Exception evm_tag err),t) ->Ydw o t ev rec.
Proof.
intros M Fr Gap Ga Ar Is Run.
assert(Tr:forall x y,Yy y=Yy x ->Ydw o x ev rec ->Ydw o y ev rec)
by(intros x y E;exact(Yrf o x y ev rec E)).
destruct(YDo _ _ _ QCg.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v&last&Path&Here&Bind)].
{ exact(Tr s t(Yf5 _(@Yd53 F)_ child_prefix_is_read_only s t _(proj1 M)Early)Is). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(Yf5 _(@Yd53 F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:Yy v=Yy s)by exact(eq_trans(eq_sym Data)Keep0).
assert(Iv:Ydw o v ev rec)by exact(Tr s v MGv Is).
assert(Cv:code v=Yi)by(rewrite(Yll _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybn in Bind,Here;rewrite Yaox in Bind,Here.
assert(Avoid:@Y83 F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YJa x vs p ls rt Look)as(-> &_).
exact(Yjw(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd7w true _ _ _ _(strlit "cm")One(strlit "child_message")Yaow launch_tail err Cv Avoid Here Bind)
as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YJa(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct Ar as(fp&sp&Fp&Sp&Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(YP7(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m& -> &Lo&Hi&Gm).
destruct(YVK(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region&Rlo&Rhi&Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(Yll _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfSr site fin m err Cs Cm Tail)as Same.
assert(Isite:Ydw o site ev rec).
{ apply(Yfyw v site o ev rec fp sp m Fr Gap);
[unfold Y8,YaL in*;rewrite Gv;exact Ga|exact Fpv|exact Spv|exact Lo|lia|lia|exact Gm| |exact Iv].
intros a A;apply Outside;unfold Yxa;lia. }
pose proof(Tr site fin Same Isite)as Ifin.
pose proof(eq_trans Exit End)as SF.
apply(Tr fin t);[|exact Ifin].
unfold Yy;rewrite(f_equal(@memory 64 F)SF:memory t=memory fin),(f_equal(@globals 64 F)SF:globals t=globals fin);reflexivity.
Qed.

 
Lemma Yfyy {F}(s t:state 64 F)ev rec err:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y8 s ->child_arena s rec ->
Yay s ev rec ->
evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->Ydw s t ev rec.
Proof.
intros M Fr Gap Ga Ar Sx Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfSo s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Ydw s u ev rec).
{ apply(Yfyl s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in*;tauto. }
assert(Il:Ydw s last ev rec).
{ destruct Cases as[-> | ->].
- exact(Yfyv u last s ev rec err Mu Fr Gap Iu Branch).
- apply(Yfyx u last s ev rec err Mu Fr Gap);[| |exact Iu|exact Branch].
+unfold Y8,YaL in*;rewrite Gl;exact Ga.
+unfold child_arena in*;rewrite Gl;exact Ar. }
apply(Yrf s last t ev rec);[|exact Il].
unfold Yy;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.

Import QbHD Q7S.
Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem Yfyz {F}(start e t:state 64 F)f0 ev rec exn:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL e ev rec)site f args) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh f0,e)=(Some(Exception(strlit "EvmErr")exn),t) ->
Ydw e t ev rec/\YiG t ev rec.
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Ykw(Yh f0))=fst(Ykw(Yot op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target Yg6[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yh f0)))QDW.after_started))
by(destruct Kind as[->| ->];reflexivity).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YfSn op _ e t exn Op Args Cut M Run)as[Early|(pre&en&mid&Prefix&Data&Inner&_&Throw&End)].
- destruct(Yfyt start e t e f0 ev rec _ Kind Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bw&Bt&_).
exact(conj Bw(conj(proj1(proj1 Bw))Bt)).
- pose proof(Yfyt start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Prefix Logic.I)as Ipre.
pose proof(rjbL_data e pre en ev rec(eq_sym Data)Ipre)as Ien.
destruct Ien as((Sen&Oen) &Ben&Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof(Yfyy en mid ev rec exn Men Fe Gap Aen Ca Sen Throw)as(Sm&Om).
pose proof(Yffk en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)Throw)as Bm.
assert(Et:Yy t=Yy mid)by exact(f_equal(@Yy F)End).
split.
+apply(Yrf e mid t ev rec Et);split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
+exact(Ysm mid t ev rec Et Bm).
Qed.
End QpW.

Module Qkb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QcW Qbp Qah QbX Qf4 Qak QY Qhz Qe2 Qam Qao Qbh Qa8 QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9.

Import Qoy QdB Qkf Qeo QxW QV9 QcZ Qk4 QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 Q5f Qkm Qu1 QVx QeN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QkM QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50 QbD8.
Import Qiw Qd8 Qav QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qaw Qjd Qel Qbg Qbw QQ QbD6 QbCx QbAJ QyK Qay Qhw Qm6 Qa2 Qbq Qag QJs Qj8 QgA Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QZ QbM QeF Qab Qaa QD8 Qng QUX QtM Qb3.
Import SourceSemantics.
Import QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QeN QaE QbDF QbDJ QbDL Q0y Qkl Qx7 Qbz Qro QbDK QaG QFZ Qa62 Qa3 Qbn QcA Qe2 Qpm QbDI Qrj QqM Q0Z QJs Qbh Qj8 QaB Qyx Qd8 Qav QbM QyK QjE Qk5 Qon QhY Qkd Qbg Qe8 Qkw Qx6 Qi7 QbU QeF Qbw QaK Qbc QhP Qo2 Qh2 Qa2 Q7S QDW QaN QoU.

Import QbDM.

Import QpC Qgl Qak QhR Qc0 QwW QBz Qmd QiG QaP QqM Qe5 Qx7 Qbr QcD QBN Qa7 Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 QgM QnE QCg Qqa.

Import QbDN Qjs QbDO QDx QJs QbHD QxQ QyK QaN QbU Qe8 Qel QaKt Q2y Qa7b.

Import QJa QJe QII QK3 QqB Qdy QKy QlJ QI8 QjK Qig QIu QaK Qacq Qn5 Qlc Q0y QFZ Qrj Qa62 QiW QtD QEr QDF QCq Qbj QwC QCD QDB QdH QhE Qb8 QDw Qas Qa5 Qfi Qcp QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QMT QoU QO1 QadS QDa QEk QoA.

Import QBo QGQ Qnr Qzm Qrb QwR QnO QbZ Qb4 QNm QA5 QJp QLg QkA Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qbe Qcy Qh9 QAC QN6 QW4 QDk.

Import QNg QmD QlN Qmr Qkh Qax QkS QNf Qbq Qb7 Qdv QbAw QbAv QOa Qgu.

Import QlL QMS QuA Qnc Qda Qap QY Qac.
Import QoQ QiT Qgp Qkg Qqi Qa3 QaO Qa6 QbF Qkn QBk Qd9 Qbn Qj7 ProtectedGlobal QaG QU QcA.

Import Qeh QAe Qiu Qyl Qdt QkY QaZ QZ Qjv QQN Qay Qwg.

Import Qq7 Ql5 Qa1 QxO QEW QxI MessageFields.

Import QbT QaM Qy3 QbDT Qxm QjU Qmi QsJ Q48 Qjt QbDV Qj4 QdG QaU QN QT QJ Qah Qce Qaa Qab Qao QbBO Qsk QqG QBp Qkl Qk4 QbDX QaF.

Import QzA QWH Qyy QAw QVT QRq QdM QaH Qae QkM QbA9 Q5f QGK Qd4 QdL QHT QO6 QN4 Qym QtZ QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 QaJ Qat QaE Qaqc QHS QwY Qcg Qqm QtM Qro Qbz Qqx Qbc QQ QN2 QaS Qad Qb3 QU8 QFh QkN QgA QaX Qc4 Qj8 Qfb QbY Qh7 QAf QcZ QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 QjE Qk5 Qbw Qet QbM Qav.

Import Qzg Qba QbEO QqH Q7S QcK QaB QbI Qbi Qbh QRT Qkw QqE Qwe Qa9c Qag Qbg QC2 QlW Qch QjP QQ1 QCd QbDL QpW QD5 QbDK Qog Qd8 Qpm QaD Qa0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Theorem Yfz0 {F}(start e y o:state 64 F)ev rec r:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_callcode))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(before_mark YbX(Yh guestFn_op_callcode),e)=(r,y) ->YaW r ->
rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj3 Ypt(effect_function cc_bnd 5)(before_mark YbX(Yh guestFn_op_callcode))=true)
by exact cc_prefix_checked.
refine(YAa _ e Q T _(YoW _ _ Q T cc_bnd _ M 5)M Ypt _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold cc_bnd,Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgI YbX _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YFm start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydr YhW(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfys x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Definition qbb {F}(o:state 64 F)ev rec(x:state 64 F):=Ydw o x ev rec/\Yad x ev.

 
Lemma Yfz1 {F}(x z o:state 64 F)ev rec:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(None,z) ->
qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx&Ox) &Bx)Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:Qay.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbC _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y6L entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
split.
- apply(Yfyl x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[Yjv List.In]in*;tauto.
- apply(YiL x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
intros i I;unfold Yj;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(unfold YmJ in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold YmJ in I;cbn in J,I;intuition lia.
Qed.

 
Lemma Yfz2 {F}(s t o:state 64 F)ev rec:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YyZ,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change YyZ with(Seq(match YyZ with Seq a _=>a|_=>panLang.Skip end)(match YyZ with Seq _ b=>b|_=>panLang.Skip end))in Run.
destruct(Ya4 _ _ _ _ Run)as(m1&Push&Rest).
assert(Ck1:Yef(effect_function YcH 1)(match YyZ with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
pose proof(YMp s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(Ysl _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(YQ _ _ _ _ Push M)as M1.
change(match YyZ with Seq _ b=>b|_=>panLang.Skip end)with(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))
(Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])
(Seq(match YyZ with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)(match YyZ with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end))))in Rest.
destruct(YdU _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya4 _ _ _ _ Eu)as(m2&Rc&Stores).
assert(Qd:qbb o ev rec d)by exact(conj Bm1(proj2 Wm1)).
pose proof(Yfz1 d m2 o ev rec M1 Fe Gap Qd Rc)as Q2.
pose proof(YQ _ _ _ _ Rc M1)as M2.
destruct(Ya4 _ _ _ _ Stores)as(m3&St1&St2).
assert(W1:Yvn Yjv(match YyZ with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match YyZ with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
assert(W2:Yvn Yjv(match YyZ with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match YyZ with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
change(match YyZ with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)with(panLang.Store
(match YyZ with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match YyZ with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St1.
change(match YyZ with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end)with(panLang.Store
(match YyZ with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match YyZ with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St2.
destruct Q2 as(B2&P2).
pose proof(Yfym m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(YfSh m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(Yfym m3 _ o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(YfSh m3 _ ev rec _ _ W2 Fe P3 St2)as P4.
assert(E:Yy(YcQ m1 u(strlit "empty"))=Yy u)by reflexivity.
split;[exact(Yrf o u _ ev rec E B4)|exact(proj2(Ysm u _ ev rec E P4))].
Qed.


 
Lemma Yfz3 {F}(s t o:state 64 F)ev rec ex:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YyZ,s)=(Some(Exception evm_tag ex),t) ->
qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change YyZ with(Seq(match YyZ with Seq a _=>a|_=>panLang.Skip end)(match YyZ with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:Yef(effect_function YcH 1)(match YyZ with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match YyZ with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(YAd _(Ym7 16)_ Ck m t ex(proj1(YQ _ _ _ _ Push M))Rest).
- split;[exact(YMp s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(Ysl _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.

 
Theorem Yfz4 {F}(start e t:state 64 F)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return ret),t) ->
(Ydw e t ev rec/\Yad t ev) \/
(exists en mid,reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
destruct(YgF _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(Yfz0 start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaD _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydw e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YMp m last e ev rec QDW.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ysl QDW.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yy t=Yy last)by exact(f_equal(@Yy F)Exit).
exact(conj(Yrf e last t ev rec Et Bl)(proj2(Ysm last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfz2 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(YfZQ _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QDW.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+left.
destruct(Yfyq en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSk en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy F)SFm).
apply Tail;split.
*apply(Yrf e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Ysm mid m ev rec Em Pm)).
Qed.

 
Theorem Yfz5 {F}(start e t:state 64 F)ev rec exn:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh guestFn_op_callcode,e)=(Some(Exception(strlit "EvmErr")exn),t) ->
Ydw e t ev rec/\YiG t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,Yl t=Yl x ->qbb e ev rec x ->Ydw e t ev rec/\YiG t ev rec).
{ intros x SF(Bx&Px);assert(Et:Yy t=Yy x)by exact(f_equal(@Yy F)SF).
exact(conj(Yrf e x t ev rec Et Bx)(Ysm x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(YDo _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Yfz0 start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt&Pt&_).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfz0 start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjbL e ev rec x ->child_arena x rec).
{ intros x((Sx' &_) &_&Ar).
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx'))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&IfRun&TailRun)|(_&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydw e t ev rec/\YiG t ev rec).
{ intros(Bm&Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(YMp m last e ev rec QDW.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(Ysl QDW.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+exact(Tail(Yfz2 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+destruct(YfZQ _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
*subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y1Z m last _ Hs TailRun)as(v&Bad);discriminate Bad.
*pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfyq en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSk en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy F)SFm).
apply Tail;split.
{ apply(Yrf e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(Ysm mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+exact(FromQ last Exit(Yfz3 u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+destruct(YfZS _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en&mid&Inner&MGen&GT&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfyy en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm&Om).
pose proof(Yffk en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:Yl t=Yl mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
*split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
*exact(proj2 Bm).
Qed.
End Qkb.

Module QbNF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QcW Qbp Qah QbX Qf4 Qak QY Qhz Qe2 Qam Qao Qbh Qa8 QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9.

Import Qoy QdB Qkf Qeo QxW QV9 QcZ Qk4 QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 Q5f Qkm Qu1 QVx QeN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QkM QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50 QbD8.
Import Qiw Qd8 Qav QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qaw Qjd Qel Qbg Qbw QQ QbD6 QbCx QbAJ QyK Qay Qhw Qm6 Qa2 Qbq Qag QJs Qj8 QgA Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QZ QbM QeF Qab Qaa QD8 Qng QUX QtM Qb3.
Import SourceSemantics.
Import QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QeN QaE QbDF QbDJ QbDL Q0y Qkl Qx7 Qbz Qro QbDK QaG QFZ Qa62 Qa3 Qbn QcA Qe2 Qpm QbDI Qrj QqM Q0Z QJs Qbh Qj8 QaB Qyx Qd8 Qav QbM QyK QjE Qk5 Qon QhY Qkd Qbg Qe8 Qkw Qx6 Qi7 QbU QeF Qbw QaK Qbc QhP Qo2 Qh2 Qa2 Q7S QDW QaN QoU.

Import QbDM.

Import QpC Qgl QwW QBz Qmd QiG QqM Qe5 Qx7 Qbr QcD QBN Qa7 Qaw QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM QnE QCg Qqa.

Import QbDN Qjs QbDO QDx QJs QbHD QxQ QyK QaN Qe8 Qel QaKt Q2y Qa7b.

Import QJa QJe QII QK3 QqB QKy QlJ QI8 QjK Qig QIu QaK Qacq Qn5 Qlc Q0y QFZ Qa62 QiW QtD QEr QDF QCq Qbj QwC QCD QDB QdH QhE Qb8 QDw Qas Qa5 Qfi Qcp QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QMT QoU QO1 QadS QDa QEk QoA.

Import QBo QGQ Qnr Qzm Qrb QwR QnO QbZ.

Import QNm QA5 QJp QLg QkA Qcz Qai QcO QbB Qau Qa4 Qaj Qcm Qcy Qh9 QAC QN6 QW4.

Import QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QbAw QbAv.

Import QlL QMS QuA Qnc Qda QoQ QiT Qgp Qkg Qqi QaO Qa6 QBk Qj7 QcA.

Import Qeh QAe Qiu Qyl Qdt QkY QaZ QZ.

Import QQN Qay Qwg.

Import Qq7 Ql5 Qa1 MessageFields.

Import QbT QaM Qy3 QbDT Qxm QjU Qmi QsJ Q48 Qjt QbDV Qj4 QdG Qab QbBO Qsk QqG QBp Qkl Qk4 QbDX QaF.

Import QzA QWH Qyy QAw QVT QRq QdM QaH Qae QkM QbA9 Q5f QGK Qd4 QdL QHT QO6 QN4 Qym QtZ QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 Qat QaE Qaqc QHS QwY Qcg Qqm QtM Qro Qbz Qqx Qbc QN2 QaS Qad Qb3 QU8 QFh QkN QgA Qc4 Qj8 Qfb Qh7 QAf QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 QjE Qk5 Qbw Qet QbM Qav.

Import Qzg.

Import QRT Qkw QqE Qwe Qa9c Qbg QC2 QlW Qch QjP QCd QbDL QpW QbDK Qog Qd8 Qpm Qa0.

Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QY QdU QxI Qam QxO Qgu QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qac QaD.

Import QaU Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.


Import QbEO QqH Q7S QD5 QQ1 QcK QaB QbI Qbi Qbh Qkb QT3 QJd Q3O.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Yfz6 {F}(x z:state 64 F)ev body leaves r:
code x=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->
List.forallb(YbNs(Ydr leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->
bound_frame_writes(Ydr leaves)[64;72;192]body=true ->Ypk body=true ->evaluate(body,x)=(r,z) ->
forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory z a=memory x a.
Proof.
intros C Ev Fe Calls Glob Slots CW Body.
pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(YGl x z ev body leaves r C Ev Calls Glob Slots CW Body)as Keep.
intros a A;apply Keep;intros i I E;subst a.
destruct A as[A|[A|(j&J&E)]];
[rewrite Off in A by(cbn in I;intuition lia);lia|rewrite Off in A by(cbn in I;intuition lia);cbn in I;intuition lia
|apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in I,J;intuition lia);cbn in I,J;intuition lia].
Qed.

 
Lemma Yfz7 {F} root(start o:state 64 F)ev rec site args:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "charge_state_gas")args ->
YcE root start(rjbL o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(Yfz6(set_locals ls(dec_clock x))z ev _ YbNy r(proj1 Mx)Ev Fe
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(rjbL_write x z o ev rec Fe Gap(YfZU(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.

Definition qbbC {F}(o:state 64 F)ev rec(x:state 64 F):=Ydw o x ev rec/\Yad x ev.

 
Lemma Yfz8 {F} root(start o:state 64 F)ev rec site args:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "credit_state_gas_refund")args ->
YcE root start(qbbC o ev rec)site(strlit "credit_state_gas_refund")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YfZT Look)as ->.
destruct Ix as((Sx&Ox) &Bf).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(Yfz6(set_locals ls(dec_clock x))z ev _[strlit "min"]r(proj1 Mx)Ev Fe
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body)as Kp.
pose proof(YfZV(set_locals ls(dec_clock x))z r(proj1 Mx)Body)as Gl.
split;[exact(Yfyr x z o ev rec Fe Gap Gl Kp(conj Sx Ox))|].
apply(YiL x z ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.

 
Theorem Yfz9 {F}(start e y o:state 64 F)ev rec r:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_call))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(before_mark YbX(Yh guestFn_op_call),e)=(r,y) ->YaW r ->
rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj3 Ypt(effect_function YNc 5)(before_mark YbX(Yh guestFn_op_call))=true)
by exact call_prefix_checked.
refine(YAa _ e Q T _(YoW _ _ Q T YNc _ M 5)M Ypt _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YNc,cc_bnd,Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgI YbX _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YFm start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydr YhW(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account") ||bool_decide(strlit "get_account"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;left;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ia;subst f.
assert(Wa:(Ydr YhW(strlit "is_account_alive") ||bool_decide(strlit "is_account_alive"=strlit "get_account") ||bool_decide(strlit "is_account_alive"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "is_account_alive")args Wa ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Cg;subst f.
exact(Yfz7 _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfys x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Definition YfzA:=match YBw with Seq a _=>a|_=>panLang.Skip end.
Definition YfzB:=match YBw with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition cr_s1:=match YfzB with Seq a _=>a|_=>panLang.Skip end.
Definition cr_s2:=match YfzB with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Definition cr_if:=match YfzB with Seq _(Seq _ c)=>c|_=>panLang.Skip end.
Definition st_a(p:panLang.prog 64):=match p with panLang.Store a _=>a|_=>panLang.Const(n2w 0)end.
Definition st_v(p:panLang.prog 64):=match p with panLang.Store _ v=>v|_=>panLang.Const(n2w 0)end.
Example cr_shape:
YBw=Seq YfzA(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))
(Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])(Seq cr_s1(Seq cr_s2 cr_if)))) /\
cr_s1=panLang.Store(st_a cr_s1)(st_v cr_s1) /\cr_s2=panLang.Store(st_a cr_s2)(st_v cr_s2).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YfzC f:=bool_decide(f=strlit "credit_state_gas_refund").
Example cr_checks:
Yef(effect_function YcH 1)YfzA=true/\Yef(effect_function YfzC 5)cr_if=true/\
Yvn Yjv(st_a cr_s1)(st_v cr_s1)=true/\Yvn Yjv(st_a cr_s2)(st_v cr_s2)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma YfzD {F}(s t o:state 64 F)ev rec:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YBw,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
destruct cr_shape as(Sh&S1&S2).
destruct cr_checks as(Ck1&Ckf&W1&W2).
rewrite Sh in Run.
destruct(Ya4 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YMp s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(Ysl _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(YQ _ _ _ _ Push M)as M1.
destruct(YdU _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya4 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Yfz1 d m2 o ev rec M1 Fe Gap(conj Bm1(proj2 Wm1))Rc)as(B2&P2).
pose proof(YQ _ _ _ _ Rc M1)as M2.
destruct(Ya4 _ _ _ _ Stores)as(m3&St1&Rest2).
destruct(Ya4 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S1 in St1;rewrite S2 in St2.
pose proof(YQ _ _ _ _ St1 M2)as M3.
pose proof(YQ _ _ _ _ St2 M3)as M4.
pose proof(Yfym m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(YfSh m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(Yfym m3 m4 o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(YfSh m3 m4 ev rec _ _ W2 Fe P3 St2)as P4.
set(Q:=qbbC o ev rec).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _(Bx&Px);exact(conj(Yrf o x y ev rec E Bx)(Yen x y ev E Px))).
assert(Calls:forall site f args,YfzC f=true ->YN site f args ->YcE cr_if m4 Q site f args)
by(intros site f args B Here;apply bool_decide_spec in B;subst f;exact(Yfz8 cr_if m4 o ev rec site args M4 Fe Gap Here)).
pose proof(Yup cr_if m4 Q T _(YoW cr_if m4 Q T YfzC Calls M4 5)M4 cr_if Ckf m4 None u(reached_root _ _)(conj B4(proj2 P4))IfR Logic.I)as(B5&P5).
assert(E:Yy(YcQ m1 u(strlit "empty"))=Yy u)by reflexivity.
split;[exact(Yrf o u _ ev rec E B5)|exact(Yen u _ ev E P5)].
Qed.

Lemma YfzE {F}(s t o:state 64 F)ev rec ex:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YBw,s)=(Some(Exception evm_tag ex),t) ->
qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change YBw with(Seq(match YBw with Seq a _=>a|_=>panLang.Skip end)(match YBw with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:Yef(effect_function YcH 1)(match YBw with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match YBw with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(YAd _(Ym7 16)_ Ck m t ex(proj1(YQ _ _ _ _ Push M))Rest).
- split;[exact(YMp s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(Ysl _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.

Theorem YfzF {F}(start e t:state 64 F)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) ->
(Ydw e t ev rec/\Yad t ev) \/
(exists en mid,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct call_cut as(Cut0&Sh&FT).
destruct(YgF _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(Yfz9 start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaD _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydw e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YMp m last e ev rec QDW.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ysl QDW.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yy t=Yy last)by exact(f_equal(@Yy F)Exit).
exact(conj(Yrf e last t ev rec Et Bl)(proj2(Ysm last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(YfzD u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(YfZe _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QDW.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+left.
destruct(Yfyq en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSk en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy F)SFm).
apply Tail;split.
*apply(Yrf e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Ysm mid m ev rec Em Pm)).
Qed.

Theorem YfzG {F}(start e t:state 64 F)ev rec exn:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh guestFn_op_call,e)=(Some(Exception(strlit "EvmErr")exn),t) ->
Ydw e t ev rec/\YiG t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct call_cut as(Cut0&Sh&FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,Yl t=Yl x ->qbb e ev rec x ->Ydw e t ev rec/\YiG t ev rec).
{ intros x SF(Bx&Px);assert(Et:Yy t=Yy x)by exact(f_equal(@Yy F)SF).
exact(conj(Yrf e x t ev rec Et Bx)(Ysm x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(YDo _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Yfz9 start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt&Pt&_).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfz9 start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjbL e ev rec x ->child_arena x rec).
{ intros x((Sx' &_) &_&Ar).
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx'))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&IfRun&TailRun)|(_&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydw e t ev rec/\YiG t ev rec).
{ intros(Bm&Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(YMp m last e ev rec QDW.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(Ysl QDW.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+exact(Tail(YfzD u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+destruct(YfZe _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
*subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y1Z m last _ Hs TailRun)as(v&Bad);discriminate Bad.
*pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfyq en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSk en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy F)SFm).
apply Tail;split.
{ apply(Yrf e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(Ysm mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+exact(FromQ last Exit(YfzE u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+destruct(YfZf _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en&mid&Inner&MGen&GT&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfyy en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm&Om).
pose proof(Yffk en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:Yl t=Yl mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
*split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
*exact(proj2 Bm).
Qed.
End QbNF.

Module QyR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import QdU Qdt QfG Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 QfU QsB QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv QdI QiZ QaH Qn8 QaD QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY.

Import QHT Qbu Qbm QdQ Qi3 QaO Qjq Qep QaL QaX QkF QcW Qbp Qah QbX Qf4.

Import Qhz Qao Qa8 QhL QeY Qlu QkW QiV Qnr QlJ QdH QQC QSo.

Import QUU QU7 QVb QA5 Qi8 Qjv Qqi Qd9.

Import Qoy Qkf Qeo QxW QV9 QcZ QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qqm QkD QpU QaU QeV QjR.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q50 QbD8.
Import Qiw QRN Qet QwG QPM QoN QfN QbD7 QbCy QEo QCd Qae QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 Qbq Qh7 Qqx Qfb QDe QlH QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QbDF QbDJ QbDL Q0y Qro QbDK QFZ Qa62 Qa3 Qe2 QbDI Qrj Q0Z QJs Qj8 QaB Qyx QbM Qk5 Qon QhY Qkd Qx6 Qi7 QeF Qbw Qbc QhP Qo2 Qh2 Qa2 Q7S QDW QoU QbDM QeN QbDC QkM.

Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP QqM Ql5 QaZ Qe5 Qx7 Qkl Qq7 Qbr Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs QbDO Qbh Qpm QDx Qd8 QqH QxQ QyK QjE Qbg QaN Qch QbU Qog Qay Qkw Qe8 QqE Qwe Qa9c Qel QlW QaKt Q2y Qa7b QjP QC2.
Import asm.
Import QtD QEr QDF QCq Qbj QwC QCD QDB QdH QhE Qb8 QDw Qas Qa5 Qfi Qcp QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QMT QoU QO1 QadS QDa QEk QoA.

Import QBo QGQ Qnr Qzm Qrb QwR QnO QbZ.

Import QNm QA5 QJp QLg QkA Qcz Qai QcO QbB Qau Qa4 Qaj Qcm Qcy Qh9 QAC QN6 QW4.

Import QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QbAw QbAv.

Import QlL QMS QuA Qnc Qda QoQ QiT Qgp Qkg Qqi QaO QBk Qj7 QcA.

Import Qeh QAe Qiu Qyl Qdt QkY QaZ QZ.

Import QQN Qay Qwg.

Import Qq7 Ql5 Qa1 MessageFields.

Import QbT QaM Qy3 QbDT Qxm QjU Qmi QsJ Q48 Qjt QbDV Qj4 QdG Qab QbBO Qsk QqG QBp Qkl Qk4 QbDX QaF.

Import QzA QWH Qyy QAw QVT QRq QdM QaH Qae QkM QbA9 Q5f QGK Qd4 QdL QHT QO6 QN4 Qym QtZ QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 Qat QaE QJa QJe QII QK3 QqB QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm QtM Qro Qbz Qqx Qbc QN2 QaS Qad Qb3 QU8 QFh QkN QgA Qc4 Qj8 Qfb Qh7 QAf QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 QjE Qk5 Qbw Qet QbM Qav.

Import Qzg.

Import QRT Qkw QqE Qwe Qa9c Qbg QC2 QlW Qch QjP QbEO QqH Q7S QQ1 QT3 QcK QaB Qbi Qbh.

Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QY QdU QxI Qam QxO Qgu QbI QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qac QaD.

Import QaU Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.

Import QD5 Q3O.
Import Base.
Import Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi QN Qk5 QJ Qa7 Qbi QD5 QXU.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import QD5 QQ1 QT3 QJd QXU QbEU QCd Qke QaER.
Local Opaque Yi guestAst evaluate dispatcher.

 
Fixpoint lr2(p:prog 64):option(list(exp 64)):=
match p with
|panLang.Skip=>Some[]
|panLang.Return e=>Some[e]
|Seq a b|If _ a b=>match lr2 a,lr2 b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end
|Dec _ _ _ p|DecCall _ _ _ _ p=>lr2 p
|panLang.Store _ _=>Some[]
|panLang.Call(Some(None,None))_ _=>Some[]
|_=>None end.

Theorem YfzH {F} p xs:lr2 p=Some xs ->
forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists expr st,List.In expr xs/\ reached root start(panLang.Return expr)st/\eval st expr=Some ret.
Proof.
revert xs;induction p;intros xs Check;cbn[lr2]in Check;
repeat match type of Check with context[match ?x with Some _=>_|None=>_ end]=>
match x with lr2 _=>fail 1|_=>destruct x end end;
try discriminate Check;
intros root start st0 t ret At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
all:try solve[repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;
repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run;
try(injection Run as Run _;discriminate Run)].
all:lazymatch goal with At:reached _ _(Dec _ _ _ _)_|- _=>
destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];
destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as ->_;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body] |_=>idtac end.
all:lazymatch goal with At:reached _ _(DecCall _ _ _ _ _)_|- _=>
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run];
destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;
destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run;
destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;
destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as ->_;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;split;[exact A|split;[exact L|exact Cl]]|exact B|exact S|exact T]]|exact Body] |_=>idtac end.
all:try solve[
destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];
destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as ->_;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body]].
all:try solve[
destruct(lr2 p1)as[lefts|];[|discriminate Check];destruct(lr2 p2)as[rights|];[injection Check as<-|discriminate Check];
destruct(evaluate(p1,st0))as[[r|]u]eqn:First;
[injection Run as -> <-;destruct(IHp1 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))First)as(x&st&In&R&E);
exists x,st;split;[apply in_or_app;left;exact In|auto]
|destruct(IHp2 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First))Run)as(x&st&In&R&E);
exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[
destruct(lr2 p1)as[lefts|];[|discriminate Check];destruct(lr2 p2)as[rights|];[injection Check as<-|discriminate Check];
destruct(eval st0 e)as[[[w]| | ]|]eqn:G;try discriminate Run;
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Branch;
destruct(negb _)eqn:Z in Run,Branch;
[destruct(IHp1 _ eq_refl _ _ _ _ _ Branch Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;left;exact In|auto]
|destruct(IHp2 _ eq_refl _ _ _ _ _ Branch Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run];
destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;
destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run;
destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;
destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as ->_;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;auto|exact B|exact S|exact T]]|exact Body]].
all:try solve[
injection Check as<-;destruct(eval st0 e)eqn:E;[|discriminate Run];destruct(_<=?_)in Run;[injection Run as ->_|discriminate Run];
exists e,st0;split;[now left|auto]].
all:repeat match goal with q:(_*_)%type|- _=>destruct q end;
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check;
cbn in Run;repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;
repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run.
Qed.

 
Example gc_rest2_returns:lr2 YcR=Some[panLang.Const(n2w 1)].
Proof. vm_compute;reflexivity. Qed.
Lemma YfzI {F}(u last:state 64 F)v:evaluate(YcR,u)=(Some(panSem.Return v),last) ->v=ValWord(n2w 1).
Proof.
intro Run;destruct(YfzH _ _ gc_rest2_returns YcR u u last v(reached_root _ _)Run)as(e&st& [<-|[]] &_&Read).
cbn in Read;injection Read as<-;reflexivity.
Qed.

 
Definition Ysg(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "start_child") |_=>false end.


Definition YfzJ:=match prefix_target Ysg[]YcR with Some(Seq(panLang.Call _ _ a)_)=>a|_=>[]end.
Definition YhO:prog 64:=panLang.Call(Some(None,None))(strlit "start_child")YfzJ.
Example sc_cut:prefix_target Ysg[]YcR=Some(Seq YhO(panLang.Return(panLang.Const(n2w 1)))).
Proof. vm_compute;reflexivity. Qed.






 
End QyR.

Module Qsu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QcW Qbp Qah QbX Qf4 Qak QY Qhz Qe2 Qam Qao Qbh Qa8 QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9.

Import Qoy QdB Qkf Qeo QxW QV9 QcZ Qk4 QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 Q5f Qkm Qu1 QVx QeN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QkM QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50 QbD8.
Import Qiw Qd8 Qav QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qaw Qjd Qel Qbg Qbw QQ QbD6 QbCx QbAJ QyK Qay Qhw Qm6 Qa2 Qbq Qag QJs Qj8 QgA Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QZ QbM QeF Qab Qaa QD8 Qng QUX QtM Qb3.
Import SourceSemantics.
Import QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QeN QaE QbDF QbDJ QbDL Q0y Qkl Qx7 Qbz Qro QbDK QaG QFZ Qa62 Qa3 Qbn QcA Qe2 Qpm QbDI Qrj QqM Q0Z QJs Qbh Qj8 QaB Qyx Qd8 Qav QbM QyK QjE Qk5 Qon QhY Qkd Qbg Qe8 Qkw Qx6 Qi7 QbU QeF Qbw QaK Qbc QhP Qo2 Qh2 Qa2 Q7S QDW QaN QoU.

Import QbDM.

Import QpC Qgl QwW QBz Qmd QiG QqM Qe5 Qx7 Qbr QcD QBN Qa7 Qaw QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM QnE QCg Qqa.

Import QbDN Qjs QbDO QDx QJs QbHD QxQ QyK QaN Qe8 Qel QaKt Q2y Qa7b.

Import QJa QJe QII QK3 QqB QKy QlJ QI8 QjK Qig QIu QaK Qacq Qn5 Qlc Q0y QFZ Qa62 QiW QtD QEr QDF QCq Qbj QwC QCD QDB QdH QhE Qb8 QDw Qas Qa5 Qfi Qcp QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QMT QoU QO1 QadS QDa QEk QoA.

Import QBo QGQ Qnr Qzm Qrb QwR QnO QbZ.

Import QNm QA5 QJp QLg QkA Qcz Qai QcO QbB Qau Qa4 Qaj Qcm Qcy Qh9 QAC QN6 QW4.

Import QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QbAw QbAv.

Import QlL QMS QuA Qnc Qda QoQ QiT Qgp Qkg Qqi QaO Qa6 QBk Qj7 QcA.

Import Qeh QAe Qiu Qyl Qdt QkY QaZ QZ.

Import QQN Qay Qwg.

Import Qq7 Ql5 Qa1 MessageFields.

Import QbT QaM Qy3 QbDT Qxm QjU Qmi QsJ Q48 Qjt QbDV Qj4 QdG Qab QbBO Qsk QqG QBp Qkl Qk4 QbDX QaF.

Import QzA QWH Qyy QAw QVT QRq QdM QaH Qae QkM QbA9 Q5f QGK Qd4 QdL QHT QO6 QN4 Qym QtZ QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 Qat QaE Qaqc QHS QwY Qqm QtM Qro Qbz Qqx Qbc QN2 QaS Qad Qb3 QU8 QFh QkN QgA Qc4 Qj8 Qfb Qh7 QAf QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 QjE Qk5 Qbw Qet Qav.

Import Qzg.

Import QRT Qkw QqE Qwe Qa9c Qbg QC2 QlW Qch QjP QCd QbDL QpW QbDK Qog Qpm Qa0.

Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QY QdU QxI Qam QxO Qgu QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qac QaD.

Import QaU Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.


Import QbEO QqH Q7S QD5 QQ1 QcK QaB QbI Qbi Qbh Qkb QT3 QJd Q3O Qd8 QbM Qcg.
Import Base.
Import Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi QN Qk5 QJ Qa7 Qbi.

Import QD5 QT3 QJd QXU QCd QaER.

Import QbNF Qkb Qpm Qke QyR QbEU QVy QQ1.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma Ypa {F}(o x y:state 64 F)ev rec:Yy y=Yy x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intros E(B&P);exact(conj(Yrf o x y ev rec E B)(Yen x y ev E P)). Qed.

Lemma YgV {F}(o x y:state 64 F)ev rec:Yl y=Yl x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intro E;exact(Ypa o x y ev rec(f_equal(@Yy F)E)). Qed.

 
Lemma YfzK {F}(s t o:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->
qbb o ev rec s ->qbb o ev rec t.
Proof.
intros Fe Gap Gl Kp(Bx&Bf).
split;[exact(Yfyr s t o ev rec Fe Gap Gl Kp Bx)|].
apply(YiL s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.

 
Lemma YfzL {F} root(start:state 64 F)ev rec site f args:
mapped start ->YH ev ->YcH f=true ->YN site f args ->
YcE root start(fun x=>YiG x ev rec)site f args.
Proof.
intros M Fr Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key YdAI ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YA3 f Check))as K.
exact(Ybx key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\Ybh z).
{ split;[unfold YF;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Ygq z ev ->Yad z ev ->YiG z ev rec)by(intros St Buf;split;[unfold Ya3;tauto|exact Buf]).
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

Lemma YVm {F} root(start o:state 64 F)ev rec site f args:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->YcH f=true ->YN site f args ->
YcE root start(qbb o ev rec)site f args.
Proof.
intros M Fe Gap Se Here x p ls rt r z At(Bx&Px)Enter Body Fl.
pose proof(Yj7 root start o ev rec site f args M Fe Gap Se Here x p ls rt r z At Bx Enter Body Fl)as Bz.
pose proof(YfzL root start ev rec site f args M Fe Se Here x p ls rt r z At(conj(proj1(proj1 Bx))Px)Enter Body Fl)as Pz.
exact(conj Bz(proj2 Pz)).
Qed.

 
Lemma YfzM {F} root(start o:state 64 F)ev rec site args:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "charge_state_gas")args ->
YcE root start(qbb o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(Yfz6(set_locals ls(dec_clock x))z ev _ YbNy r(proj1 Mx)Ev Fe
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(YfzK x z o ev rec Fe Gap(YfZU(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.

 
Lemma YfzN {F}(x z o:state 64 F)ev rec r:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaW r ->
qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx&Ox) &Bx)Run Flow.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDu F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YAd _(Ym7 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qay.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbC _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y6L entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
split.
- apply(Yfyl x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[Yjv List.In]in*;tauto.
- apply(YiL x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
intros i I;unfold Yj;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(unfold YmJ in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold YmJ in I;cbn in J,I;intuition lia.
Qed.

 
Lemma YfzO {F}(x z o:state 64 F)ev rec a e r:
Yvn[64;72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->
qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaW r ->qbb o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(YfzK x z o ev rec Fe Gap(proj2(Ybj _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.

 
Definition gcw {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F):=forall site f args,gc_wr f=true ->YN site f args ->
YcE q s(qbb o ev rec)site f args.

 
Lemma YfzP {F}(s t o:state 64 F)ev rec stmt r:
Yj3 YfZn(effect_function gc_bnd 5)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
gcw o ev rec stmt s ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaW r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(Ypa o x y ev rec E)).
assert(Calls:forall site f args,gc_bnd f=true ->YN site f args ->YcE stmt s Q site f args).
{ intros site f args B Here.
unfold gc_bnd in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- exact(YVm stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;exact(YfzM stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;exact(Yfz8 stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(YAa stmt s Q Transfer _(YoW stmt s Q Transfer gc_bnd Calls M 5)M YfZn _ stmt Check s r t(reached_root _ _)Qs Run Flow).
intros q Sp x r0 z At Ix Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YfZn,YfZN in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply YfZL in Rc;subst q.
exact(YfzN x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _;reflexivity. }
subst r0;destruct Ix as(Bx&Px).
split;[exact(Yfym x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(YfSh x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(YfzO x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.

 
Lemma YfzQ {F}(en u last o:state 64 F)ev rec c a b ret:
Yj3 YfZn(effect_function gc_bnd 5)a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->
reached YbB en(Seq(If c a panLang.Skip)b)u ->(forall s,reached YbB en a s ->gcw o ev rec a s) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfzP u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfzP u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

Lemma YfzR {F}(en u last o:state 64 F)ev rec c a b ex:
Yj3 YfZn(effect_function gc_bnd 5)a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->
reached YbB en(Seq(If c a panLang.Skip)b)u ->(forall s,reached YbB en a s ->gcw o ev rec a s) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfzP u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfzP u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

 
Definition YfzS {F}(o:state 64 F)ev rec(en:state 64 F):=
gcw o ev rec(before_mark gc_m1 YbB)en/\
(forall q s,reached YbB en q s ->gcw o ev rec q s) /\
(forall s,reached YbB en YgH s ->gcw o ev rec(before_mark gc_m2 YgH)s).

 
Theorem YfzT {F}(en t o:state 64 F)ev rec ret:
mapped en ->YH ev ->w2n rec+104<=w2n ev ->YfzS o ev rec en ->
qbb o ev rec en ->evaluate(YbB,en)=(Some(panSem.Return ret),t) ->
qbb o ev rec t \/
exists u last,reached YbB en YcR u/\qbb o ev rec u/\
evaluate(YcR,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct gc_checked as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(YgF _ _ _ _ C1 _ _ _ _ _(reached_root YbB en)Run)as(u&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfzP en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(Ypa o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(YfzQ en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(YgV o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(YgF _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2&last2&Path2&Site2&_&Bind2).
destruct(YjO _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfH _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(YfzP m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(Ypa o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yl t=Yl last2)by(rewrite Exit;exact Exit2).
destruct(YfzQ en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(YgV o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.

 
Theorem YfzU {F}(en t o:state 64 F)ev rec ex:
mapped en ->YH ev ->w2n rec+104<=w2n ev ->YfzS o ev rec en ->
qbb o ev rec en ->evaluate(YbB,en)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb o ev rec t \/
exists u last,reached YbB en YcR u/\qbb o ev rec u/\
evaluate(YcR,u)=(Some(Exception(strlit "EvmErr")ex),last) /\Yl t=Yl last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct gc_checked as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(YDo _ _ _ C1 YbB en en t _ ex(reached_root YbB en)Run)as[Pre|(u&last&Path&Site&Bind)].
{ left;exact(YfzP en t o ev rec _ _ K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfzP en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(Ypa o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(YfzR en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(YgV o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(YDo _ _ _ C2 YbB en m last _ ex SiteR Rest)as[Pre2|(u2&last2&Path2&Site2&Bind2)].
{ left;exact(YgV o last t ev rec Exit(YfzP m last o ev rec _ _ K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(YjO _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfH _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(YfzP m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(Ypa o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yl t=Yl last2)by(rewrite Exit;exact Exit2).
destruct(YfzR en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(YgV o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.

 
Theorem YfzV {F}(start e y o:state 64 F)ev rec r:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark Yjh(Yh guestFn_op_create))e(rjbL o ev rec)site f args) ->
(forall site f args,YfZk f=true ->YN site f args ->
YcE(before_mark Yjh(Yh guestFn_op_create))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(before_mark Yjh(Yh guestFn_op_create),e)=(r,y) ->YaW r ->
rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Fresh Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj3 Ypt(effect_function YfZl 5)(before_mark Yjh(Yh guestFn_op_create))=true)
by exact create_prefix_checked.
refine(YAa _ e Q T _(YoW _ _ Q T YfZl _ M 5)M Ypt _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YfZl in B;rewrite !orb_true_iff in B;destruct B as[[B|Cr]|Cw].
3:exact(Fresh site f args Cw Here x p ls rt r0 z At Ix Enter Body Fl).
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfZj in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
unfold cc_bnd,Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgI Yjh _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YFm start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydr YhW(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfys x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

 
Theorem YfzW {F}(start e t:state 64 F)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark Yjh(Yh guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall site f args,YfZk f=true ->YN site f args ->
YcE(before_mark Yjh(Yh guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall en,reached(Yh guestFn_op_create)e YbB en ->YfzS e ev rec en) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh guestFn_op_create,e)=(Some(panSem.Return ret),t) ->
qbb e ev rec t \/
(exists u2 last2,reached(Yh guestFn_op_create)e YcR u2/\qbb e ev rec u2/\
evaluate(YcR,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YgF _ _ _ _ YfZh _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfzV start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfZq u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypa e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(YfzT en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YgV e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMp post w' e ev rec QDW.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ysl QDW.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YgV e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YfzI u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QDW.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(Yn _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.

 
Theorem YfzX {F}(start e t:state 64 F)ev rec ex:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark Yjh(Yh guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall site f args,YfZk f=true ->YN site f args ->
YcE(before_mark Yjh(Yh guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall en,reached(Yh guestFn_op_create)e YbB en ->YfzS e ev rec en) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
(forall u2 last2 exn,reached(Yh guestFn_op_create)e YcR u2 ->qbb e ev rec u2 ->
evaluate(YcR,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->
evaluate(Yh guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YDo _ _ _ YfZh _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(YfzV start e t e ev rec _ Cs Root M Fe Gap Writers Fresh Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfzV start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfZp _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfZq u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypa e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(YfzU en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(YgV e z0 t ev rec SFt Iz).
+assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(YgV e last2 t ev rec SF3(CX u2 last2 ex(Yn _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(YfzT en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YgV e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMp post w' e ev rec QDW.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ysl QDW.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YgV e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(YfzI u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y1Z _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End Qsu.

Module QbNG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QcW QbX Qf4 Qak QY Qhz Qe2 Qam Qao Qbh Qa8 QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat QkW QiV Qnr QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9.

Import Qoy QdB Qkf Qeo QxW QV9 QcZ Qk4 QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qd4 Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 Q5f Qkm.

Import Qbp.




Import QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QwY Qqm Qro Qbz.

Import Qa1 Qgw QXS Q0Q Q1a Qah Qcg Qaqc QHS Qaqd QGQ Qzm Qc4 Qb4 Qu1 QVx QeN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QkM QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50 QbD8.
Import Qiw Qd8 Qav QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qaw Qjd Qel Qbg Qbw QQ QbD6 QbCx QbAJ QyK Qay Qhw Qm6 Qa2 Qbq Qag QJs Qj8 QgA Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QZ QbM QeF Qab Qaa QD8 Qng QUX QtM Qb3.
Import SourceSemantics.
Import QbDA Qiu Qac Qu1 QbDF QbDJ QbDL Q0y.

Import QbDK QFZ Qa62 Qa3 Qe2 QbDI Qrj Q0Z QJs.

Import QaB Qyx QbM QyK QjE Qk5 Qon QhY Qkd Qbg Qx6 Qi7 QbU QeF Qbw QhP Qo2 Qh2 Qa2 Q7S QDW QoU QbDM QbDC.

Import QT QN QpC Qgl Qak Qa1 QU QY QhR Qc0 Qap QwW QBz Qmd QiG QaK Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qab Qbz QcA QgM QZ Qgp QiT QbF QnE QJ QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 QaF.
Import QbDN QdX QRT Qjs Qwe Qe8 QbDO QjP Qbh Qpm QDx Qd8 QkM QbA9 Q5f QGK Qd4 QdL QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qb4 Qa6 QNm QA5 Qro QtM Qkn Qd9 QJp QLg QkA QcO Qaf Qau Qa4 Qcm Qbe QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 QaJ Qat Qbc QN2 QaS Qad Qb3 QU8 QaX Qc4 Qj8 Qfb QAf QcZ QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP Qet QbDP QFh QkN QgA Qav QbY Qba Qh7 Qqx QbB Qcz Qai QG Qaa Qaj QQ QaE Qzg QeN QqG.
Import SourceSemantics Parameters.
Import QtD QEr QDF QCq QbZ Qbj QwC QCD QDB QdH QhE QDw Qas Qa5 Qfi Qcp QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QbDT Qxm QjU Q48 Qjt QbDV Qj4 Qab QqG QBp Qkl Qk4.


Import QbEQ QbEP QAM QdQ Qat QaE Qcm Q3k Qc4 Qpd Qb8 QIg QUL QYE QJN QAt Qh7 Qj8 QgF QxX QSN QgA QPb QKI QnH QbDa Q4m QwH QaR QmS QIi Q5m QTS QbDb QSk Qaz Qnt QTL QCi Qcz Qnz QE0 QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 QMT QoU QO1 QadS QiP QsJ QDa QEk QGK Qad QbBO QoN QoA Qsk QU8.

Import QFh Qcy Qh9 QAC QN6 Qmi QW4 Qgy QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QdG QbAw QbAv.

Import QlL Qqx QMS Qbz QuA Qnc Qda Qqm QAf QoQ QiT Qgp Qkg Qqi Qcg QaO Qa6 QBk Qj7 QcA.

Import Qeh QAe Qiu Qyl Qdt QkY QaZ QZ.

Import QQN Qwg.

Import Qq7 Ql5 Qa1 MessageFields.

Import QbT QaM Qy3 Qd4 Qro QfN QkN QbDX QRN Qb3 QaF.

Import QN2 QzA QWH Qyy QAw QVT QRq QdM QaH QaS Qae QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 Qk5 Qbw Qet QbM Qav.

Import Qzg QyK QjE QaN Qog Qay Qe8 Qel QaKt Q2y Qa7b.


Import QRT Qkw QqE Qwe Qa9c Qbg QC2 QlW Qch QjP QxQ Qbr QbEO Q7S QQ1 QcK QaB Qbi Qbh.

Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QY QdU QxI Qam QxO Qgu QbI QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qac QaD.

Import QaU Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.

Import QD5 Q3O QbES QT3 QJd QbET QVy QbEU QXU QbEV QbEW Qke Qyx Qfb QwG QqH.
Local Opaque Yi guestAst evaluate dispatcher.

Import QFs Qj8 Qd8 QbM Qh7 Qqx.
Open Scope N_scope.

 
Lemma YBZ {F}(origin s t:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
Ydw origin s ev rec ->Yad s ev ->Ydw origin t ev rec/\Yad t ev.
Proof.
intros Fr Gap Gk Mem(Sx&Ob)Buf.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[split|].
- exact(YJf s t ev rec Fr Gap Gk Mem Sx).
- intros a A;rewrite Mem;[exact(Ob a A)|].
destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);change(dimword 64)with 18446744073709551616;lia);lia|lia].
- apply(YiL s t ev);[apply Gk;cbn;tauto| |exact Buf].
intros i I;unfold YmJ in I;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbNG.

Module Qsz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QcW Qbp Qah QbX Qf4 Qak QY Qhz Qe2 Qam Qao Qbh Qa8 QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9.

Import Qoy QdB Qkf Qeo QxW QV9 QcZ Qk4 QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 Q5f Qkm Qu1 QVx QeN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QkM QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50 QbD8.
Import Qiw Qd8 Qav QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qaw Qjd Qel Qbg Qbw QQ QbD6 QbCx QbAJ QyK Qay Qhw Qm6 Qa2 Qbq Qag QJs Qj8 QgA Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QZ QbM QeF Qab Qaa QD8 Qng QUX QtM Qb3.
Import SourceSemantics.
Import QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QeN QaE QbDF QbDJ QbDL Q0y Qkl Qx7 Qbz Qro QbDK QaG QFZ Qa62 Qa3 Qbn QcA Qe2 Qpm QbDI Qrj QqM Q0Z QJs Qbh Qj8 QaB Qyx Qd8 Qav QbM QyK QjE Qk5 Qon QhY Qkd Qbg Qe8 Qkw Qx6 Qi7 QbU QeF Qbw QaK Qbc QhP Qo2 Qh2 Qa2 Q7S QDW QaN QoU.

Import QbDM.

Import QpC Qgl QwW QBz Qmd QiG QqM Qe5 Qx7 Qbr QcD QBN Qa7 Qaw QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM QnE QCg Qqa.

Import QbDN Qjs QbDO QDx QJs QbHD QxQ QyK QaN Qe8 Qel QaKt Q2y Qa7b.

Import QJa QJe QII QK3 QqB QKy QlJ QI8 QjK Qig QIu QaK Qacq Qn5 Qlc Q0y QFZ Qa62 QiW QtD QEr QDF QCq Qbj QwC QCD QDB QdH QhE Qb8 QDw Qas Qa5 Qfi Qcp QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QMT QoU QO1 QadS QDa QEk QoA.

Import QBo QGQ Qnr Qzm Qrb QwR QnO QbZ.

Import QNm QA5 QJp QLg QkA Qcz Qai QcO QbB Qau Qa4 Qaj Qcm Qcy Qh9 QAC QN6 QW4.

Import QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QbAw QbAv.

Import QlL QMS QuA Qnc Qda QoQ QiT Qgp Qkg Qqi QaO Qa6 QBk Qj7 QcA.

Import Qeh QAe Qiu Qyl Qdt QkY QaZ QZ.

Import QQN Qay Qwg.

Import Qq7 Ql5 Qa1 MessageFields.

Import QbT QaM Qy3 QbDT Qxm QjU Qmi QsJ Q48 Qjt QbDV Qj4 QdG Qab QbBO Qsk QqG QBp Qkl Qk4 QbDX QaF.

Import QzA QWH Qyy QAw QVT QRq QdM QaH Qae QkM QbA9 Q5f QGK Qd4 QdL QHT QO6 QN4 Qym QtZ QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 Qat QaE Qaqc QHS QwY Qqm QtM Qro Qbz Qqx Qbc QN2 QaS Qad Qb3 QU8 QFh QkN QgA Qc4 Qj8 Qfb Qh7 QAf QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 QjE Qk5 Qbw Qet Qav.

Import Qzg.

Import QRT Qkw QqE Qwe Qa9c Qbg QC2 QlW Qch QjP QCd QbDL QpW QbDK Qog Qpm Qa0.

Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QY QdU QxI Qam QxO Qgu QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qac QaD.

Import QaU Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.


Import QbEO QqH Q7S QD5 QQ1 QcK QaB QbI Qbi Qbh Qkb QT3 QJd Q3O Qd8 QbM Qcg.
Import Base.
Import Qx7 Qa56 QNd Qa55 Qa53 Qbr QaN Qat QaE Qc7 QcV QbS Qqt QQi Qk5 Qa7 Qbi.

Import QD5 QT3 QJd QXU QCd QaER.

Import QbNF Qkb Qpm Qke QyR QbEU QVy QQ1 QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU QZ QY Qdp QfK Qgf Qg0 Qi9 QBI Qdz QdM Qgj Qc6 QaG Qqr QpF Qdj QfB Qbo QaB Qfl Qaw QvH Qlt Qno Qfj Qb2 Qah Qve Qfk QaY QiB Qcw QzI Qdn QaW QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj.

Import Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd QM8 Qait Qar.
Import words alignment.
Import panSem.
Import QaA Qbd QcF Qbs Qbj QaI Qaq Qas QaQ Qad Qbt QaW Qae.
Import SourceSemantics Parameters.
Import Qcv Qdy Qais QfQ QMI QdF Qgm Qkc Qf7 Qgg.

Import QQl Qcw Qj0 QcB Qdv Qjb Qnd Qh8 QVR QcF Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW Qaq QaI Qfi QlS Qbp.
Import Ast HostMemory.
Import Qb1z Qau Qan Qaj Qu4 QbL Qfd QgB Qaa QdF Qqd QG Qam QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qbw QDq QRZ QS6 QeP QcN QbG QbZ QaF Qadb Qb9 QUT Qfi QpK Qadc QjI QHk QzW Qacx Qte Qacy QfB QuD.


Import Qaw.

Import QaB QU QQ QnT Qab QJ Qac Qno QfL QhZ Qb2 Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QgD Qbt.

Import Qaam Qacu Qbz.

Import Qoh QPZ Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun Qaz Q1c QwP Qr2 QMe.

Import QOs Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw QCJ QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail QM8 Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QSK Qg6 QUm QsN QWF Qgr Qbj Qbp QPD Q47 QR1.
Import extra.
Import Qag QcD QaP QaO QbJ QaG QZ QgT Qfl QdT Qdd QaK Qbi QcU Qlf QbO QgV Qai QbH QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM QlE Qih Qjn Qdp Qgf QiO QhN QfK QfB Qmj QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ Qak Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd Qc8 Qey Qa9 Qan Qab Qdi Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.


Import QQl QMI QajB Qb9H QVn QwZ Q47 QR1 QsN QPD Qbj Qbp QUm QWF.

Import QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix Qb9I Qb9E Qb9J Qnw QZA QN QT Qae Qad Qbf QBb QsS Qfo Qam Qxo QzF Qc5 QbL QaB QaS Qah QHj Q2Q Q1w Qfg Qdo Qvp Qaf QG Qau QQ QacR Qbw QJ QaN QaD Qaw Qac QU Qb9L Qb9K QOh QgB Qqd QOd QbT.
Import option.

Import Qa3 ProtectedGlobal Qdk QaL Qag QaE.
Import Qyp Qaj8 QJ8 Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl QjX QmN.


Import QfQ QfM Qsh Qbv QbX Qcv Qcs Qqh Qor QqD Qao QbN Qla Qlm Qax Qad QvE QMm QiO Qft QyH QqZ Qql Qan Qj2 QcT QFN QaS Qcb Ql3 QcY QfO Qey Qgc QdR Qow QcG Qdx QiY Qgi QR3 QPM Q0Z Qu1 QEk Qbp Qae QbJ Qjd QCd Qel QUX Qh2 Qx6 QlH.

Import Qa1 QXS Q0Q Q1a Qah Qaqc QHS Qaqd QGQ Qzm QbB Qai QG QeN QqG QbEO Q7S QbEM QWI QbT QaM Qzg Qps Qjo QbEQ QD5 QQ1 QbEP Qam QXd Qyl Qbm Qf5 QAM Qaa QdQ QjE Qk5 QbU Qy3 QbY QaJ Qat QaE Qcm Q3k QiN QcZ Qc4 Qpd Qb8 QIg QUL QkN QYE QJN QoN QAt QFh Qet QxX QSN QAf QbDP QbDX QnH Qbe QbDa Q4m QaR QmS Q5m QTS QbDb QSk Qaz QTL QCi Qcz Qnz QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 Qac QxQ Qbr QbES QT3 QJd QbET QVy QbEU QXU QbEV QbEW Qke Qyx Qfb QwG QqH Qg7 QQ4 Qcq QFs.

Import Qwk QadF Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QLg QeF Qe2 QbCV Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QY Qe3 QdQ Qr6 Qb7 QaL Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ QnO QGe Qac QaB Qay Qam Qnr QaJ QeF Qab Qps QaX Qjo QaD QIC Qag Qbm Qeo QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QaT QcP QbH QbB Qr7 Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QbBs QbC6.
Import Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU QdX QhP QqB QbM QdH QaF QQ Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m Qi7.
Import list.
Import QbCr QqB QbCs QbCt QbCu QTj Qgy Qd3 QUy Qb3 Qbw QAt Qcu QeN QaR Qet QbP Qfb QDa QiP QsJ QGK QwG QPM QoN QfN QN2 Qk2 QqA QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qe5.

Import QjK QpO.

Import QhR Qim Qav Qhq Qig QaP QfU.

Import QcZ QX0 Qk4 QQt QFo Qgp QaD Q1G Qnc QTJ.

Import Q3j QaS QT QN QU QY Q0P Qaw QTe QQk Q2W QaG QaK Qnu Qak QQ Qa6 Qap QZ.
Import QOF Q3G Q2a QbF QbK QbZ QYn QX3 Qda ProtectedGlobal Qa3 Qac.
Import QJA QKS Qyy QYO QAw.
Import ffi.
Import QBu Qwr QxS QGE Qvf Qep Qfa Qta QBW QBX QFt QGd QjQ Qye QiN QF9 QFR Qgn Qi8 QbY QGx QIs QzB QqN.



Import QqR QcP QDY QnV.

Import Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T QZ4 Q4l Q2e QLI Qf0 Qb9y QYC Qy0 QbK Qgh QbA1 Q68 QzA Qmy.

Import Qsx QKD QPe Qb9h QbA2.

Import Q2f QgO QiX.


Import Qn6 Qd5 QbA8 QRG QAw QWH Qpt QEk QDa.

Import QmS QoA.


Import Qmi Qsk QbAB Qf4 Qxi QkT Qu1 Qbp QbAO QbAN QbA6 QOK QwI QeX QbS Qmk QgT Qgv Qn8 QiZ Qbc Ql6 Qgs Qnv QdM Qlw.

Import Qm4 QuW Qej Qw4 QoT QyD Qdj QO0 QKT Quy QdI.

Import Qxy QaCj Qlt Qec Q5s QRq Q58 Q5e QaBh QaO QSs Qyy QR4 QRt QSd QvH QSe Qys QLq Qgf Qsp QPj QgP QRX QxG QSI QSf QTf QlP QJn QTb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 QHQ Qjx QVG QVH QCJ QTE QV2 QeT QWm QWb QfB QpK QW9 QV3 QW0 Ql2 QabT QfK QXI Q3h QabZ Qabd Qaba Qib Qdo QbEV QbEW QadB QadC QadD QUx QaAD Q6j Qaqx QtM QgA QXx QbBw QbBb Q7F Qrs QaMi Qkw.

Import QbDa QbCU Q4m QgF QkM QbCO Qd3 QUy QDS QwH Qmz QbP QIi QuC Qxa Qjp QdE QhQ QMU QEo QVC Qe2 QeF Qeo Qoy Qb49 Qj7 Qo2 Qb4A QPb QPM QoN QN2 QGK Qkm QVx QiD Q1X Qb7X QbEu QQT.


Import Qmp QPY Q1W QvI QacJ QaZX Q8M Qde Qcn QaEy Qfc Qiw QLE QTJ Qjt QjU QaqR Qd9 QU6 QVF QkS.

Import Qiy Ql9 Qce Qb7 QdO Qro QKL QL9 Qk1 QN6 Qqm Qcz Quj Qda QcO Qg7 QgN QgH Qd4 QPK QnO Qgy QaU Qt7 QI2 QlL QwJ QdP Qbq Q1l Qjy QmD QNg QbEw QbBO QfN QsJ QbDT QRN QiP QwM Qnc QdK QaqS Qj4 QdG QU8 QwG Qet Qb3 Qcy Qh9 QkA QFh QWI QeN Qzg Q2G QIl QPZ QaV Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY Qby Qco Qa9 Qbk Qf2 QbE QfC Qam Qa1 Qag QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 QbN Qab QcT Qey Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qca QeR Qes Qf3 QbA Qdc Qdz Qa5 QfL QhZ Qb2 Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG QcW QSJ Q7m Q5P Qf8 QYN QiW Q7J Q8k QwC QYU Q6i Q7K Qun Q1c QXy QwP QWF QUm Q8I Q7L Q8N Q8Y Q9c QpC Qgl QhR Qc0 Qba QwW QBz Qmd QiG Qa0 Qog QqM Ql5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq Qa3 QoQ Qkg Qbh QCD QDB QiU QDw QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk QBp QkG QGT QjE.

Import QYd Qadq QBJ QajI QajN QajR Q8Z.


Import Q8D QajE.

Import Qpa Qbw QbX QadX QaMh QEa QadW Qbu QEN QadY Qbg Qk5 Qadl.

Import QEs QFc Qhz Q2H Qbf Q5l Qadp QXn QLf Q8j QajX Qiz Qajn QajW.

Import QbF1 QAX.

Import QZA QaL QaE Qat Qb4 QaJ QaX Qrb Qa4 Qbe QbF2 Qk3 QbGi QbEP QbGj Qaf QbGk QbGn QQH QAh Qf5 QbGo QbGp QbGg QoU QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qb8 Qjv QkN QbH3 QbH4.

Import QbH5 QbH6 Qps Qcm Qjo QbHI.

Import QGL QbEt QbEv QT QU QaZ Qaw Qig Qay QbD QdU Qdt QcK Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import QNk Qll QFo QvU QQ.

Import Qdy Qr4 QjW QV7 QeZ Qbd QY QjI QM8 Qg6 Qbb Qac QbQ Qad Qbt QaW QbEX QPD Qxe QbJ Qfd Qad5 Qcg Qgw Qsg QD8.

Import Qaj QG Qiu QVw Qdh QbEr Qbn Qa6 Qan Qai QbH Qav QakH QbEs Qn5 Q0R QqH Qke QbB QDx Qpm QRR QGt Q2u Q2I Qae QVk Qid Q8H QdX Qi2 QIK QIf QdH Qb9a QO5 Qqj Qfv QakQ QoR Qwb Qpd Qfb Qyr QzR Qnw QR1 QkE QS6 QeP Qas Qaq QaF Qbo QaB QgB Qii QaH Qak QadZ QDr Qadj Qadk Qada Q9G QOs QO4 Qgr Qaz QgL QG8 QVB Qr2 QeI QajT QajU QmG QSK QWc QFs Qj8 Qd8 QbM Qh7 Qqx.

Import Qwm QaA QbG.
Import Qoe QlS QB1 Qkk QaI Qbj Qfi QbU QgD QqZ ProtectedGlobal Qah.
Import QUT QDq QRZ QcN QoX Qcp Qb9 QhE Qacp Qbz QaxW QaR Qw2 QDy QtN QaxV QaQ QkB QED QCF QHy Qawe QHZ Qb08 QkU QaC QaxO Qax2 QzD Qax Qdk QZz QqE Qwe QJ QaN Qbr QN Qao QjH QMH QbZ Q0s QaMR QdW Qaa Qap QfW Qsu QbHJ QKp QbNG Qjl Qmc Qnk Qkd QbT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YV4 {F}(x z:state 64 F)r:panSem.code x=Yi ->evaluate(Yh guestFn_htab_set,x)=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];
try match goal with|- FLOOKUP _ ?k=_=>exact(YbG k _(Ybx k 7)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.

 
Theorem YfzY {F}(s t o:state 64 F)ev rec r hp addr ret:
YH ev ->w2n rec+104<=w2n ev ->w2n Yz<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YeYu en fin hp r addr(n2w 1)rv(YhG s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YV4 en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YBZ o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
exact(YgV o fin t ev rec FrT(conj Bf Pf)).
Qed.


 
Theorem YfzZ input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec+104<=w2n ev ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(Y2W input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YsV en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(YsV en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(YsV en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YsV en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKC en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(YBZ o en z ev rec Fe Gap Gk High Bs Ps).
Qed.

Lemma Y18 {F}(s t:state 64 F)ex:
panSem.code s=Yi ->evaluate(Yh guestFn_warm_address,s)=(Some(Exception(strlit "EvmErr")ex),t) ->False.
Proof.
intros C Run.
assert(Ck:evm_error_free(evm_safe_callee 16)(Yh guestFn_warm_address)=true)by(vm_compute;reflexivity).
exact(YAd _(Ym7 16)_ Ck s t ex C Run).
Qed.

 
Definition Yfza {F}(rec:word 64)(x:state 64 F):=exists ev r hp addr,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\Yj x ev 168=Word(Yx r) /\
YaP x hp r/\Yo x hp/\w2n hp<=w2n Yz/\Ya x(strlit "addr")addr/\w2n Yz<=w2n rec.

 
Lemma Yfzb {F} root(start o:state 64 F)ev rec site args:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x))) ->
YcE root start(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' &r0&hp&addr&Ev' &S168&Row&Hp&Lim&Addr&HL).
pose proof Ix as((Sx&_) &_).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as<-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypa o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YfzY(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y18(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


 




 
Definition ga_rt(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,
Yam en bs pl rows n bo arr tx log builder msg fence first/\account_key_phase true en tx key/\Ya en(strlit "addr")key.

 
Lemma Yfzc input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z/\
ga_rt(set_locals ls(dec_clock x))) ->
YcE root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypa o x _ ev rec eq_refl Ix).
destruct(YeV _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YfzZ input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


 
Lemma YNe {F}(x:state 64 F)site f args p ls rt:
YN site f args ->QJ.entry_call x f args p ls rt ->child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter.
Qed.

 
Lemma YrZ {F}(a u e x z:state 64 F)mark body site f args p ls rt r lower:
reached YA a body e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
reached(before_mark mark body)e site x ->YN site f args ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
lower<=clock z/\reached YA a p(set_locals ls(dec_clock x)).
Proof.
intros Rd DRun Low At Here Enter Body.
destruct(YgI mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
assert(Rp:reached YA a p(set_locals ls(dec_clock x)))
by exact(reached_child _ _ _ _ _ _ R'(YNe x site' f args p ls rt H' Enter)).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rp DRun Body)as Ck.
split;[lia|exact Rp].
Qed.
End Qsz.

Module QbNH.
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
Import list.
Import QbMc QvS Qqp QDI QbMu QbNC QbEi QbEg Qar QT QU Qbf QdI Qvz QrP Qh3 QaC QQ Qa8 Qac QN Qa2 Qaz Qby QFg Qay.
Import QbN5 Q47 QsN FirstDirectRows QBn QbMb.
Import QbND Qjg QGb QbN6 QbNE QbEh Qap Qcg Qsz Qab Qamn Qae QJ Qao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem storage_read_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeS c bs addr ->G c ->R c ->evaluate(Yfv,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfv c YBh mid/\
evaluate(YBh,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
(forall ev rec,YH ev ->Ya3 c ev rec ->Ya3 mid ev rec) /\
Ya mid(strlit "addr")addr/\YeS mid bs addr/\YbF mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yfv Yh guestFn_get_storage body]in Run.
destruct(Ywr Yfv c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YDP)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YEU c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjp c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Site))as Mx.
destruct(YbC _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>
assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y2u _ _ _ _ _ Mark))). }
pose proof(YeXs c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
refine(Yfyj c(set_locals(locals x1)y)ev rec scratchStart Fr(proj1 Fr)_ _ Stack).
+intros key I.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qvz.YeYw)as ->.
exact(eq_trans(YV4(set_locals ls2(dec_clock x1))y _(proj1 Mx)E key I)
(f_equal(fun gs=>FLOOKUP gs key)G1)).
+intros a High;exact(eq_trans(YfaL x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+destruct(YbC _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(YjV bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YhH c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHm c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YfyQ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yif c c1 bs addr eq_refl Key))as Kz.
exact(YfyR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(YhH z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(Yif z1 x1 bs addr eq_refl Kz) (YQ _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YXt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Ycn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y2t c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfyh head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
*refine(Yfyf head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcN z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YEa c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QbNH.

Module QbNI.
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
Import QaB QbEi QT QU Qbf QaN Qaw Q2b QJ Qac Qbo QN Qfu Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Local Abbreviation hit:= (If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip:prog 64).
Local Abbreviation lookup:= (Call(Some(Some(Local,strlit "v"),None))(strlit "stor_lookup")
[panLang.Load One(Op Add[Var Global(strlit "bs");Const(n2w 32)]);Var Local(strlit "addr");Var Local(strlit "key")]:prog 64).
Local Abbreviation miss:= (Seq record_call Yco).

Lemma Yfzd {F} root(start s t:state 64 F)tail val:
reached root start(Seq hit tail)s ->evaluate(Seq hit tail,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.

Theorem Yfze {F} root(start s t:state 64 F)addr val:
reached root start YBh s ->code s=Yi ->Ya s(strlit "addr")addr ->
evaluate(YBh,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/exists en fin before last rv,
reached root start(Yh guestFn_record_pre_state_read)en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin/\Ya before(strlit "addr")addr/\
reached root start Yco before/\evaluate(Yco,before)=(Some(panSem.Return val),last) /\Yl t=Yl last.
Proof.
intros At C Key Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ye1V st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(Yfzd root start after last(Seq lookup(Seq hit miss))val Post Tail)as[Same|(Visit0&More)].
{ left;exact(eq_trans Same Frame). }
destruct(YaD lookup _ _ _ _ eq_refl More)as(step&Call&Next).
assert(Visit1:reached root start(Seq hit miss)step)by(eapply reached_child;[exact Visit0|apply seq_right_run;exact Call]).
assert(C0:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Data:Yl step=Yl s/\Ya step(strlit "addr")addr).
{ destruct(Yq6 _ _ _ _ _ Call)as(vv&pc&ll&sh&v2&u&_&Lk&R& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C0 D Lk)as ->.
split;[exact(eq_trans(Ye1V(set_locals ll(dec_clock after))u v2 C0 R)Frame)|apply Yat;[discriminate|exact K]]. }
destruct Data as(Frame2&K2).
destruct(Yfzd root start step last miss val Visit1 Next)as[Same|(SeqVisit&Miss)].
{ left;exact(eq_trans Same Frame2). }
assert(Ca:code step=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Call);exact C0).
destruct(YaD record_call _ _ _ _ eq_refl Miss)as(before&Mark&End).
assert(Visit:reached root start Yco before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Yc1 step before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call step(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K2|auto]]]]].
Qed.
End QbNI.
