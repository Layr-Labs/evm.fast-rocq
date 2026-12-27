From Candidate Require Import ProofBatch0054 ProofBatch0009 ProofBatch0000 ProofBatch0077 ProofBatch0004 ProofBatch0053 ProofBatch0074 ProofBatch0062 ProofBatch0023 ProofBatch0014 ProofBatch0061 ProofBatch0005 ProofBatch0057 ProofBatch0132 ProofBatch0138 ProofBatch0079 ProofBatch0088 ProofBatch0043 ProofBatch0047 ProofBatch0013 ProofBatch0044 ProofBatch0055 ProofBatch0102 ProofBatch0052 ProofBatch0046 ProofBatch0091 ProofBatch0084 ProofBatch0097 ProofBatch0035 ProofBatch0001 ProofBatch0076 ProofBatch0063 ProofBatch0045 ProofBatch0042 ProofBatch0056 ProofBatch0051 ProofBatch0015 ProofBatch0049 ProofBatch0069 ProofBatch0059 ProofBatch0067 ProofBatch0089 ProofBatch0093 ProofBatch0018 ProofBatch0120 ProofBatch0016 ProofBatch0080 ProofBatch0065 ProofBatch0126 ProofBatch0060 ProofBatch0124 ProofBatch0026 ProofBatch0024 ProofBatch0006 ProofBatch0136 ProofBatch0094 ProofBatch0095 ProofBatch0131 ProofBatch0103 ProofBatch0034 ProofBatch0058 ProofBatch0037 ProofBatch0038 ProofBatch0036 ProofBatch0071 ProofBatch0022 ProofBatch0130 ProofBatch0068 ProofBatch0073 ProofBatch0099 ProofBatch0072 ProofBatch0129 ProofBatch0086 ProofBatch0083 ProofBatch0075 ProofBatch0028 ProofBatch0007 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0003 ProofBatch0031 ProofBatch0011 ProofBatch0030 ProofBatch0025 ProofBatch0032 ProofBatch0033 ProofBatch0039 ProofBatch0118 ProofBatch0081 ProofBatch0082 ProofBatch0121 ProofBatch0027 ProofBatch0064 ProofBatch0050 ProofBatch0012 ProofBatch0019 ProofBatch0041 ProofBatch0040 ProofBatch0106 ProofBatch0078 ProofBatch0104 ProofBatch0020 ProofBatch0112 ProofBatch0137 ProofBatch0096 ProofBatch0123 ProofBatch0110 ProofBatch0119 ProofBatch0100 ProofBatch0070 ProofBatch0134 ProofBatch0133 ProofBatch0114 ProofBatch0125 ProofBatch0105 ProofBatch0127 ProofBatch0116.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory Basic.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
From Stdlib.Sorting Require Permutation.
From Stdlib Require List.

Module QG0.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qas QY QT QAf QU QZ QaE QOZ QQ QRU Qab Qbd QJ QhW Qag QbK QWF QXw Qtg QcZP QPs Qhq QT6 QaH QML QN Qam Qar QaJ Qad Qgy QyN QaR Qb0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation js := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Definition credit_index_state {F}(s:state 64 F)bs tx key:=
read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
exists hp r,heap_ptr_at s hp /\gas_cell s tx 16=Word(table_address r) /\
truncate_row s hp r /\resident_read_key hp r key.

Lemma credit_index_data {F}(s t:state 64 F)bs tx key:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
credit_index_state s bs tx key ->credit_index_state t bs tx key.
Proof.
intros D M B (Ix & Floor & Links & hp & r & H & Slot & Row & Q).
pose proof(f_equal fst D:memory t=memory s)as Mem.
pose proof(f_equal snd D:globals t=globals s)as G.
split;[exact(read_indexes_data s t bs tx Ix G M B Mem)|split].
- apply(transaction_field_floor_frame s t tx Floor);intros;unfold gas_cell;now rewrite Mem.
- split;[intros spec I;exact(linked_transaction_field_data s t tx spec D M B(Links spec I))|].
exists hp,r;split;[unfold heap_ptr_at;now rewrite G|split;[unfold gas_cell;now rewrite Mem|]].
exact(conj(truncate_row_data s t hp r Mem M B Row)Q).
Qed.

Definition bound_credit_index {F}(s:state 64 F)bs tx key:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
credit_index_state s bs tx key.

Lemma bound_credit_data {F}(s t:state 64 F)bs tx key:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
bound_credit_index s bs tx key ->bound_credit_index t bs tx key.
Proof.
intros D M B (Bs & Ts & Index);unfold bound_credit_index.
rewrite (f_equal snd D:globals t=globals s).
exact(conj Bs(conj Ts(credit_index_data s t bs tx key D M B Index))).
Qed.

Theorem credit_index_set {F}(start s t:state 64 F)bo saved ret key bs tx:
mapped start ->reached commit start js s ->credit_clear_journal s bo ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "key")key ->credit_index_state s bs tx key ->
evaluate(js,s)=(Some(panSem.Return ret),t) ->joint_credit bo saved s ->
joint_credit bo saved t /\bound_credit_index t bs tx key.
Proof.
intros Map Visit (base & pl & rows & n & arr & other & log & buf & msg & fence & first & Tables & Before & After & Gap & Log & Cap & _)
Bg Tg K0 (Reads & Floor & Links & h0 & row & H0 & Old & OldRow & Resident) Run (Group & Slot).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bg in Bs;injection Bs as <-;rewrite Tg in Ts;injection Ts as <-.
destruct(commit_jset_operands start s tx (proj1 Map)Visit Tg)as(tab & arg & value & _ & Field & Tab & Key & Value).
unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
set(builder:=BuilderKeyBuffer buf)in *.
set(R:=fun z:state 64 F=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.

destruct(returning_jset_writer_frame commit start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) Log Cap Tab K0 Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & T & K & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:heap_ptr_at en stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:R en /\read_indexes en bs tx).
{ apply(runtime_journal_keeps_read_indexes s en bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Reads Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }

assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s en bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Frame addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
account_row tab Tables Member Field)as(h & r & H & _ & Addr & (_ & Size & _) & Ready & Apart).
subst tab.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Carry:reusable_instance_ready en stop r).
{ refine(journal_prefix_reusable_row s en hp stop log r Ready _ (proj1 Span) Domain Byte Frame).
intros x len b n0 [-> ->] Seg;exact(Apart _ _ _ _ Own Seg). }
destruct(RowFrame account_row Member (Links account_row Member))
as(next & q & Next & New & Linked).
change(gas_cell en tx 16=Word(table_address q))in New.
unfold heap_ptr_at in Stop,Next;rewrite Stop in Next;injection Next as <-.
rewrite Cells in New by lia;rewrite Field in New;injection New as Eq.
assert(Same:r=q)by exact(reusable_address_unique en stop stop r q Carry (proj1 Linked) Eq).
subst q.

assert(Chosen:row=r)by(apply(reusable_address_unique s h0 hp row r(proj1 OldRow)Ready);congruence).
subst row;unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-.
assert(Order:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame s en tx Floor);intros spec I;apply Cells.
cbn[tx_rows List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Loc:gas_cell en tx 16=Word(table_address r))by(rewrite Cells by lia;exact Field).
destruct(credit_resident_step en last bs pl rows n bo arr tx log builder msg fence first stop account_row r key value v
(proj1 In) Member ltac:(discriminate) Loc Linked Stop Al (proj2 Span)
(widen_resident_read_key hp stop r key Resident (proj1 Span)) (proj2 In) Order
(fun spec I=>RowFrame spec I(Links spec I)) (path_mapped _ _ _ _ Map At) T K V Eval)
as(Final & Read' & Order' & Links' & Key' & Keep).
split.
- refine(joint_credit_frame bo saved last t End _).
split.
+ exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;split;[|exact Final].
apply(journal_return en last (function_body guestFn_htab_set) _ log (proj1(path_mapped _ _ _ _ Map At)) eq_refl Eval).
rewrite Names,!FLOOKUP_UPDATE;exact Log.
+ pose proof(settlement_floor s bo hp Group Ptr)as Fit.
unfold gas_cell;rewrite(Keep bo 72);[|left;left;right;right;right;left;left;right;left;auto|].
* rewrite Frame;[exact Slot|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Final as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NewB & NewT & _).
exact(bound_credit_data last t bs tx key (f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)
(conj NewB(conj NewT(conj Read'(conj Order'(conj Links' Key')))))).
Qed.
End QG0.

Module QHd.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QT QU QbK Q06 QG0 Qtg Qof QML QN Qar QtX QaJ Qad QaR.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation js := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Definition credit_lookup_inputs {F}(s:state 64 F)bs tx key:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
has_word s(strlit "addr")key /\credit_clear_fields s /\
(w2n key+27<=w2n tx+72 \/exists m f a,reserved_address_key s bs tx m f a key).

Theorem credit_lookup_seed {F}(s:state 64 F)bo bs tx key:
settlement_group s bo ->credit_lookup_inputs s bs tx key ->credit_index_state s bs tx key.
Proof.
intros (base & pl & rows & n & arr & other & log & buf & msg & fence & first & J & Tables)
(Bg & Tg & Addr & Fields & Mode).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bg in Bs;injection Bs as <-;rewrite Tg in Ts;injection Ts as <-.
destruct(Fields bs tx Bg Tg)as(Ix & Floor & Links).
refine(conj Ix(conj Floor(conj Links _))).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Links account_row Member)as(h & r & H & Slot & Row).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists hp,r;refine(conj Ptr(conj Slot(conj Row _))).
destruct Mode as[Low|(m & f & a & Reg)].
- destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
account_row _ Tables Member Slot)as(top & actual & Top & _ & Id & (_ & Size & _) & Ready & _).
assert(Same:actual=r)by exact(reusable_address_unique s top hp actual r Ready(proj1 Row)Id).
subst actual;change(table_bytes r=20)in Size.
pose proof(Floor account_row _ Member Slot)as Bound.
pose proof Row as((_ & _ & _ & _ & _ & _ & _ & End & pos & _ & _ & _ & Layout & _) & _).
assert(Small:w2n key+table_bytes r+7<=w2n(table_address r))by lia.
exact(proj2(relative_key_query s (table_address r) hp _ _ _ pos _ key _ _ Layout End Align (or_introl Small))).
- exact(reserved_address_key_row s bs tx m f a key account_row hp r Reg Member eq_refl Slot Ptr(proj1 Row)).
Qed.

Definition credit_index_inputs {F}(s:state 64 F)bs tx key:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
has_word s(strlit "addr")key /\credit_index_state s bs tx key.
End QHd.

Module Q6Y.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY Qh3 QZ QaNT QbK QG0 QPs Qbi QaH QML QN Qam Qar QaJ Qad Qgy QaR Qd1 Qb0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem credit_read_fresh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
credit_index_state s bs tx key ->credit_index_state t bs tx key.
Proof.
intros R H Next Grow D B W (Ix & Floor & Links & h & r & Old & Field & Linked & Q).
pose proof R as(top & _ & _ & _ & Ptr & _ & Hi & Low & Tx & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros k Fit;unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Carry:forall spec q,List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word(table_address q) ->truncate_row s hp q ->truncate_row t stop q).
{ intros spec q InQ Cell Live.
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec _ R InQ Cell)as(top & actual & _ & _ & Id & _ & Ready & Away).
assert(Eq:actual=q)by exact(reusable_address_unique s top hp actual q Ready(proj1 Live)Id);subst actual.
apply(widen_truncate_row t hp stop q Grow).
apply(truncate_row_segments s t hp q Live D B).
intros b len a Seg [L E].
pose proof Live as((Base & Wi & Str & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(FloorB & Size & Roof).
assert(P:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88))
by(left;left;right;right;right;right;right;auto).
specialize(Away _ _ b len P Seg);unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia. }
refine(conj(read_indexes_block_words s t bs pl rows n bo arr tx log builder msg fence first hp stop R Ix H Next Grow D B W)(conj _ (conj _ _))).
- apply(transaction_field_floor_frame s t tx Floor);intros spec I;exact(Cells _ (transaction_field_fits spec I)).
- intros spec I;destruct(Links spec I)as(cap & q & P & S & Tr).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
exists stop,q;split;[exact Next|split;[rewrite Cells by exact(transaction_field_fits spec I);exact S|exact(Carry spec q I S Tr)]].
- exists stop,r;split;[exact Next|split;[rewrite Cells by lia;exact Field|]].
exact(conj(Carry (Build_record_table 16 20 24 32) r (or_intror(or_introl eq_refl)) Field Linked)
(widen_resident_read_key hp stop r key Q Grow)).
Qed.
End Q6Y.

Module QHC.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import finite_map.
Import finite_map.
Import QU Q6Y QG0 QHd Qtg Qbk.
Open Scope N_scope.

Definition after_credit_lookup {F}(s:state 64 F)key:=
exists bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\credit_index_state s bs tx key.

Lemma lookup_to_commit {F}(z en:state 64 F) bo key hp stop:
settlement_group z bo ->after_credit_lookup z key ->table_heap_frame z en hp stop ->
has_word en(strlit "addr")key ->exists bs tx k,credit_index_inputs en bs tx k.
Proof.
intros (base & pl & rows & n & arr & other & log & buf & msg & fence & first & _ & R)
(bs & tx & Bg & Tg & Index) [H Next Al Span B T D E Words] Addr.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bg in Bs;injection Bs as <-;rewrite Tg in Ts;injection Ts as <-.
exists bs,tx,key;unfold credit_index_inputs;rewrite B,T.
refine(conj Bg(conj Tg(conj Addr
(credit_read_fresh z en bs pl rows n bo arr tx log _ msg fence first hp stop key R H Next (proj1 Span) D E _ Index)))).
intros a _ Fit;exact(Words a Fit).
Qed.
End QHC.

Module QdzB.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY Qh3 QT QU QZ QaD QQ QhW Qac QG0 QPs Qcg Qkq Qbi QaH QbGY QN Qam Qar QaJ Qad Qgy QaR Qd1 Qb0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

 
Theorem credit_read_peer {F}(s t en fin:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr base off hp row key ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
(base=bs /\off=72 \/base=tx /\off=8) ->
heap_ptr_at s hp ->leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
mapped s ->state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "t")(table_address row) ->has_word en(strlit "key")key ->has_word en(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
read_indexes t bs tx ->credit_index_state s bs tx addr ->credit_index_state t bs tx addr.
Proof.
intros R Which H Slot Row M Entry Exit T K V Run Keep Reads (_ & Floor & Links & h & r & Old & Field & Linked & Q).
pose proof R as(top & _ & _ & _ & Ptr & _ & Hi & _ & Tx & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(returning_marked_heap_floor (function_body guestFn_htab_set) en fin (w2n hp) ret (proj1 Me)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
(ex_intro _ hp (conj He (conj (N.le_refl _) Hi))) Run)as(stop & Next & Grow & _).
assert(Stop:heap_ptr_at t stop)by(change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Next).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Cells:forall n,n+8<=72 ->gas_cell t tx n=gas_cell s tx n).
{ intros k Fit;unfold gas_cell;apply Keep;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Carry:forall spec q,List.In spec tx_rows ->record_offset spec<>8 ->
gas_cell s tx(record_offset spec)=Word(table_address q) ->truncate_row s hp q ->truncate_row t stop q).
{ intros spec q InQ Diff Cell Live.
pose proof(apart_instances _ _(runtime_transaction_read_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec q R H InQ Diff Cell (proj1 Live) base off row Which Slot Row))as Apart.
apply(widen_truncate_row t hp stop q Grow).
apply(truncate_row_segments s t hp q Live).
- rewrite (f_equal (@memaddrs 64 F) Exit:memaddrs t=memaddrs fin),D;exact(f_equal (@memaddrs 64 F) Entry:memaddrs en=memaddrs s).
- rewrite (f_equal (@be 64 F) Exit:be t=be fin),B;exact(f_equal (@be 64 F) Entry:be en=be s).
- intros b len a Seg Within.
destruct(proj1 Live)as(L & W & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents L Wide b len Seg)as(Low & Len & Top).
rewrite (f_equal (@memory 64 F) Exit:memory t=memory fin),<-(f_equal (@memory 64 F) Entry:memory en=memory s).
exact(reusable_set_segment en fin hp row key(n2w 1)ret (proj1(truncate_row_frame s en hp row Entry Row))
He Hi Me T K V Run b len a Low Len Top ((proj1(apart_as_segments _ _))Apart b len Seg) Within). }
refine(conj Reads(conj _ (conj _ _))).
- apply(transaction_field_floor_frame s t tx Floor);intros spec I;exact(Cells _ (transaction_field_fits spec I)).
- intros spec I;destruct(N.eq_dec(record_offset spec)8)as[Eq|Ne].
+ destruct(proj1 Reads)as(cap & q & P & S & Tr & _).
exists cap,q;rewrite Eq;exact(conj P(conj (proj2 S) Tr)).
+ destruct(Links spec I)as(cap & q & P & S & Tr).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
exists stop,q;split;[exact Stop|split;[rewrite Cells by exact(transaction_field_fits spec I);exact S|exact(Carry spec q I Ne S Tr)]].
- exists stop,r;split;[exact Stop|split;[rewrite Cells by lia;exact Field|]].
exact(conj(Carry (Build_record_table 16 20 24 32) r (or_intror(or_introl eq_refl)) ltac:(discriminate) Field Linked)
(widen_resident_read_key hp stop r addr Q Grow)).
Qed.
End QdzB.

Module Qb5G.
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
Import Qdq Qaw QakI Qas QT QU QjZ QQ QG0 QdzB Qpq QaH QN Qar QaJ QMK QsX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Section Marks.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:Qas.builder_region)(msg fence first addr:word 64).
Local Abbreviation R:=(runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(message_table_regions bs pl rows n bo arr tx log builder fence first).
Local Abbreviation P:=(fun st=>credit_index_state st bs tx addr).

Lemma credit_tx_mark a:
R ->mapped x ->table_resident_key_at x tx 8 20 a ->has_word x(strlit "addr")a ->
evaluate(mark_read_call 8 "addr",x)=(None,y) ->P x ->P y.
Proof.
intros Rm Mx Q A Mark I.
pose proof I as((_ & Bl) & _).
pose proof Rm as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof Q as(h & item & Ptr & Field & Linked & _).
destruct(returning_mark_read x y 8 "addr" tx (table_address item) a (proj1 Mx) Ts Field A Mark)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
refine(credit_read_peer x y en fin bs pl rows n bo arr tx log builder msg fence first addr tx 8 h item a ret
Rm (or_intror(conj eq_refl eq_refl)) Ptr Field Linked Mx Entry Exit T K V Body _ _ I).
- intros c;apply(owning_transaction_read_mark_owned x y bs tx msg fence first owns
(Build_record_table 8 20 24 32) "addr" a Rm (or_introl eq_refl) Mx A Mark tx 72 c);left;right;auto.
- pose proof(transaction_read_keeps_block_index x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" a Rm Bl (or_introl eq_refl) Mx A Mark)as By.
destruct(returning_transaction_mark_keeps_resident_key x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" 20 a (or_introl eq_refl) ltac:(cbn;lia) Mx Rm Q A Mark)as(_ & hp & r & H & Slot & Row & Size & _).
split;[exists hp,r;auto|exact By].
Qed.

Lemma credit_block_mark a v:
R ->mapped x ->table_resident_key_at x bs 72 20 a ->has_word x(strlit "addr")a ->
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return v),y) ->P x ->P y.
Proof.
intros Rm Mx Q A Mark I.
pose proof I as((Ac & _) & _).
pose proof Rm as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
pose proof Q as(h & item & Ptr & Field & Linked & _).
destruct(returning_block_mark x y bs (table_address item) v (proj1 Mx) Bs Field Mark)
as(en & fin & ret & key & Entry & Exit & Input & T & K & V & Body).
refine(credit_read_peer x y en fin bs pl rows n bo arr tx log builder msg fence first addr bs 72 h item key ret
Rm (or_introl(conj eq_refl eq_refl)) Ptr Field Linked Mx Entry Exit T K V Body _ _ I).
- intros c;apply(owning_block_read_mark_owned x y bs tx msg fence first owns v Rm Mx Mark tx 72 c);left;right;auto.
- pose proof(block_mark_keeps_account_index x y bs pl rows n bo arr tx log builder msg fence first v Rm Ac Mx Mark)as Ay.
destruct(returning_block_mark_keeps_resident_key x y bs pl rows n bo arr tx log builder msg fence first
a v Mx Rm Q A Mark)as(_ & hp & r & H & Slot & Row & Size & _).
split;[exact Ay|exists hp,r;auto].
Qed.
End Marks.
End Qb5G.

Module Q7a.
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
Import QbP QUH QLY QaHj QT QU Qav Qap Qak QGF Qv8 Qdh QQ QcZ Qcy Qab Qai QIu QJ Qg6 Qag QG0 Q6Y Qb5G Qeu Qpq Qaa QaH QFu QN Qmw QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem indexed_credit_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
credit_index_state s bs tx key ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\ credit_index_state t bs tx key.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Seed.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (fun st=>credit_index_state st bs tx key) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run Seed).
- intros x y R E I;exact(credit_index_data x y bs tx key (f_equal (@memory_globals HostMemory.HostMemory) E)
(f_equal (@memaddrs 64 HostMemory.HostMemory) E)(f_equal (@be 64 HostMemory.HostMemory) E) I).
- intros x y addr R _ Mx Q A Mark I.
exact(credit_tx_mark x y bs pl rows n bo arr tx log builder msg fence first key addr R Mx Q A Mark I).
- intros x y addr v R _ Mx Q A Mark I.
exact(credit_block_mark x y bs pl rows n bo arr tx log builder msg fence first key addr v R Mx Q A Mark I).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia) Rm Sponge Nib Before Read)|].
exact(credit_read_fresh x y bs pl rows n bo arr tx log builder msg fence first hp next key Rm H Hn (proj1 Span) Dom Be Keep I).
Qed.

Theorem indexed_credit_lookup input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->credit_index_state en bs tx target ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
has_word en(strlit "addr")target ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first /\ credit_index_state z bs tx target.
Proof.
intros D start Root U P Time Sponge Seed RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root (function_body guestFn_get_account)en)as Visit.
destruct(reached_optional_return_high input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite get_account_shape in Visit,Run,Root.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qcy.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
destruct(indexed_credit_optional input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Root ReadSite) U P Get0 ltac:(lia) Sponge target
(table_resident_key_frame en e _ _ _ _ eq_refl Tk)
(table_resident_key_frame en e _ _ _ _ eq_refl Bk) K
(runtime_msg_state_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (credit_index_data en e bs tx target eq_refl eq_refl eq_refl Seed))as(Ry & Slot).
pose proof Ry as(hp & old & fresh & warm & L).
pose proof L as(Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(empty_fresh start en y (set_var(strlit "a")result(set_locals(locals en)y)) last z _ hp ret
M0 (Qav.declaration_base _ _ _ D) Root Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
split.
2:{ refine(credit_read_fresh y z bs pl rows n bo arr tx log builder msg fence first hp stop target Ry Ptr
(fresh_new _ _ _ _ Out)(proj1(fresh_span _ _ _ _ Out))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out) _ Slot).
intros a Low High;exact(fresh_low _ _ _ _ Out a ltac:(lia) High). }
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(runtime_lookup_layout_frame y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L
(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G (strlit "bs") ltac:(discriminate))(G (strlit "ts") ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Sponge
(lookup_layout_above_block y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End Q7a.

Module Q75.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Local Transparent guest_table.
Definition name_keys:=[strlit "journal";strlit "journal_cap";strlit "sk_buf";strlit "ws"].
Example name_keys_after_init:
forallb(fun k=>forallb(Qah.entry_ok k after_init_name)(functions guestAst))name_keys=true /\
forallb(fun k=>keeps_key k after_init_name commit && keeps_key k after_init_name clear_storage &&
keeps_key k after_init_name query)name_keys=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guest_table.

Lemma name_key_run (p:prog 64)(s t:S) r k:List.In k name_keys ->
keeps_key k after_init_name p=true ->code s=guest_table ->evaluate(p,s)=(r,t) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I Safe C Run;pose proof(proj1 name_keys_after_init)as All;rewrite List.forallb_forall in All.
exact(run_keeps_key _ _ (All k I) (p,s) C Safe _ _ Run).
Qed.

Section Steps.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.

Lemma packet_settlement (s:S):Pk s ->settlement_group s bo.
Proof.
intros((RM & _) & _ & (J & _) & _).
exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj J RM).
Qed.

Lemma packet_pointers (s:S):Pk s ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx).
Proof. intros((RM & _) & _);destruct RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _);exact(conj B T). Qed.

Lemma packet_fields (s:S):Pk s ->credit_clear_fields s.
Proof.
intros P b x B T;destruct(packet_pointers s P)as(Bs & Ts).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
destruct P as((_ & Ix & Fl & Lk) & _);exact(conj Ix(conj Fl Lk)).
Qed.

 
Definition heap_key (s:S)(key:word 64):=w2n key+27<=w2n bs+80 \/reserved_address_key s bs tx msg fence first key.
Definition scratch_key_at (key:word 64):=w2n heap_limit<=w2n key /\w2n key+20<=dimword 64.
Lemma packet_key_cases (s:S) key:Key s key ->heap_key s key \/scratch_key_at key.
Proof. intros [[L|H]|R];[left;left;exact L|right;exact H|left;right;exact R]. Qed.
Lemma packet_key_read (s:S) key:Pk s ->heap_key s key ->settlement_read s key.
Proof.
intros P K;destruct(packet_pointers s P)as(Bs & Ts);exists bs,tx.
refine(conj Bs(conj Ts(conj (proj1(proj2(proj1 P))) _))).
destruct K as[L|R];[now left|right;exists msg,fence,first;exact R].
Qed.

Lemma packet_key_resident (s:S) key:Pk s ->heap_key s key ->
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key.
Proof.
intros P K;destruct(packet_pointers s P)as(Bs & Ts).
exact(settlement_read_resident s bo key bs tx(packet_settlement s P)(packet_key_read s key P K)Bs Ts).
Qed.

Lemma packet_key_index (s:S) key:Pk s ->heap_key s key ->has_word s(strlit "addr")key ->credit_index_state s bs tx key.
Proof.
intros P K Addr;destruct(packet_pointers s P)as(Bs & Ts).
refine(credit_lookup_seed s bo bs tx key(packet_settlement s P)(conj Bs(conj Ts(conj Addr(conj(packet_fields s P)_))))).
pose proof(proj1(proj1 P))as(_ & _ & _ & _ & _ & _ & _ & BT & _).
destruct K as[L|R];[left;lia|right;exists msg,fence,first;exact R].
Qed.

 
Theorem packet_advance (s t:S):
Pk s ->indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning t bs tx msg fence first O ->
(forall k,List.In k name_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,heap_ptr_at s hp ->exists top,heap_ptr_at t top /\w2n hp<=w2n top) ->
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
(forall b len a,instance_segments item b len ->w2n arr+128<=w2n b ->contained_word b len a ->memory t a=memory s a) ->
Pk t.
Proof.
intros P Ix Own Names Dom Byte Heap Early High.
pose proof(packet_ws_span _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s P)as(WsLow & WsTop).
pose proof(packet_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Layout P)as Pre.
destruct P as(_ & _ & (J & Cap & Sk) & (hp & H & Al & Lim & Low & C) & Place).
destruct Layout as(_ & _ & _ & _ & _ & _ & Seg & _).
destruct(Heap hp H)as(top & Top & Grow).
split;[exact Ix|split;[exact Own|split;[|split]]].
- unfold packet_names.
split;[rewrite Names by(cbn;tauto);exact J|split;[rewrite Names by(cbn;tauto);exact Cap|]].
unfold sk_key in *;rewrite Names by(cbn;tauto);exact Sk.
- destruct Own as(h & _ & _ & _ & Ptr & A & Max & _).
unfold heap_ptr_at in Ptr,Top;rewrite Top in Ptr;injection Ptr as <-.
exists top;refine(conj Top(conj A(conj Max(conj Low _)))).
refine(cache_regions_frame s t hp top ws item C Grow (Names (strlit "ws") ltac:(cbn;tauto)) Dom Byte _).
intros b len a Reg Cell;destruct Reg as[(-> & ->)|I].
+ apply Early;unfold contained_word in Cell;lia.
+ destruct(Seg b len I)as[Lo|Hi];[|exact(High b len a I Hi Cell)].
apply Early;[|unfold contained_word in Cell;lia].
pose proof C as(_ & _ & _ & Room & Ready).
pose proof(instance_segment_after_header s hp item Ready b len I);unfold contained_word in Cell;lia.
- refine(cache_placed_slab s t ws bs item _ pl rows n bo arr tx log builder msg fence first Pre Place _).
intros a L U;apply Early;lia.
Qed.

Theorem packet_heap (s t:S) hp top:
Pk s ->table_heap_frame s t hp top ->
(forall k,List.In k name_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Pk t.
Proof.
intros P H Names.
pose proof H as[Ptr Next Al Span Bp Tp Dom Byte Keep].
pose proof P as((RM & Ix & Fl & Lk) & Own & _).
pose proof(relocation_heap s t bs tx msg fence first hp top H)as Move.
assert(Zero:w2n(n2w 0:word 64)+27<=w2n bs+80).
{ pose proof(packet_ws_span _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s P);change(w2n(n2w 0:word 64))with 0;lia. }
set(q:=set_locals(FEMPTY |+(strlit "addr",ValWord(n2w 0)))s).
assert(Pq:Pk q)by exact(packet_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s q eq_refl eq_refl eq_refl P).
assert(Index:credit_index_state s bs tx (n2w 0)).
{ refine(credit_index_data q s bs tx _ eq_refl eq_refl eq_refl (packet_key_index q _ Pq _ _)).
- left;exact Zero.
- unfold has_word,q;cbn[set_locals locals];now rewrite FLOOKUP_UPDATE. }
pose proof(credit_read_fresh s t bs pl rows n bo arr tx log builder msg fence first hp top (n2w 0)
RM Ptr Next (proj1 Span) Dom Byte (fun a _=>Keep a) Index)as(Ix' & Fl' & Lk' & _).
assert(Roof:w2n bs<=w2n hp).
{ destruct RM as(h & _ & _ & _ & Hh & _ & _ & A1 & A2 & A3 & A4 & A5 & _).
unfold heap_ptr_at in Ptr,Hh;rewrite Ptr in Hh;injection Hh as <-;lia. }
refine(packet_advance s t P (conj(proj1(Move _ RM))(conj Ix'(conj Fl' Lk'))) (proj1(Move _ Own)) Names Dom Byte _ _ _).
- intros h Hh;unfold heap_ptr_at in Hh,Ptr;rewrite Ptr in Hh;injection Hh as <-;exists top;exact(conj Next(proj1 Span)).
- intros a _ U;apply Keep;lia.
- intros b len a I _ Cell;apply Keep.
destruct P as(_ & _ & _ & (h & Hh & _ & _ & _ & C) & _).
unfold heap_ptr_at in Hh,Ptr;rewrite Ptr in Hh;injection Hh as <-.
pose proof C as(_ & _ & _ & _ & Ready).
pose proof(instance_span s hp item b len Ready I);unfold contained_word in Cell;lia.
Qed.
End Steps.
End Q75.

Module Q5Y.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qik.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75.
Section Calls.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.

Lemma name_key_safe p k:p=commit \/p=clear_storage \/p=query ->List.In k name_keys ->keeps_key k after_init_name p=true.
Proof.
intros P I;pose proof(proj2 name_keys_after_init)as All;rewrite List.forallb_forall in All.
pose proof(All k I)as A;repeat rewrite Bool.andb_true_iff in A;destruct A as((A & B) & C).
destruct P as[->|[->| ->]];assumption.
Qed.

Lemma history_words (s t:S):Pk s ->history_relocation_step log s t bs tx msg fence first ->
forall b len a,instance_segments item b len ->w2n arr+128<=w2n b ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(_ & Own & _) Step b len a I Hi Cell.
destruct Layout as(_ & Buffer & _ & _ & Below & _ & _ & Sub).
exact(proj2(Step O Own)b len (Sub b len(or_intror(or_intror I))) ltac:(lia) a Cell).
Qed.

Theorem packet_commit (s t:S) key ret:
mapped s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P Addr K Run.
pose proof P as((RM & Ix & Fl & Lk) & Own & (J & Cap & Sk) & (h & Hp & _ & Lim & _) & _).
pose proof Layout as(Order & _ & Before & After & _).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & _).
assert(Mode:separated_account_commit_key tx key \/reserved_address_key s bs tx msg fence first key).
{ destruct K as[[L|H]|R];[left;left;lia|left;right;exact H|now right]. }
destruct(transfer_early_commit_reserved s t bs pl rows n bo arr tx log builder msg fence first ret key
M RM Ix Fl Lk Order Sk Before After J Cap Addr Mode Run)as(RM' & Ix' & Fl' & Lk' & Pass & _ & Early).
assert(Step:history_transfer_step log s t bs tx msg fence first).
{ destruct Mode as[Low|Res].
- exact(history_covered_account_commit s t bs pl rows n bo arr tx log builder msg fence first ret key
M RM Ix Fl Lk Order Sk Before After J Cap Addr Low Run).
- exact(history_reserved_commit s t bs pl rows n bo arr tx log builder msg fence first ret key
M RM Ix Fl Lk Order Sk Before After J Cap Addr Res Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|exact(proj2 Step)].
refine(packet_advance O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t P
(conj RM'(conj Ix'(conj Fl' Lk'))) (Pass O Own) _ Dom Byte _ _ (history_words s t P (proj2 Step))).
- intros k I;exact(name_key_run commit s t _ k I (name_key_safe _ k (or_introl eq_refl) I)(proj1 M)Run).
- intros q Hq;unfold heap_ptr_at in Hq,Hp;rewrite Hp in Hq;injection Hq as <-.
destruct(returning_marked_heap_floor commit s t (w2n h) ret (proj1 M) eq_refl eq_refl eq_refl
(ex_intro _ h(conj Hp(conj(N.le_refl _)Lim))) Run)as(top & Top & Grow & _).
exists top;exact(conj Top Grow).
- intros a L U;exact(Early a(conj L U)).
Qed.

Theorem packet_destroy (s t:S) ret:
mapped s ->Pk s ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
Pk t /\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P Run.
pose proof P as((RM & Ix & Fl & Lk) & Own & (J & Cap & Sk) & (h & Hp & _ & Lim & _) & _).
pose proof Layout as(Order & _ & Before & After & _).
destruct(returning_indexed_storage_clear_with_early s t bs pl rows n bo arr tx log builder msg fence first ret
M RM Ix Fl Lk Order Sk Before After J Cap Run)as(RM' & Ix' & Fl' & Lk' & _ & Early).
pose proof(history_covered_destroy_storage s t bs pl rows n bo arr tx log builder msg fence first ret
M RM Ix Fl Lk Order Sk Before After J Cap Run)as(_ & Step).
pose proof Step as Pass.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|exact Pass].
refine(packet_advance O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t P
(conj RM'(conj Ix'(conj Fl' Lk'))) (proj1(Pass O Own)) _ Dom Byte _ _ (history_words s t P Step)).
- intros k I;exact(name_key_run clear_storage s t _ k I (name_key_safe _ k (or_intror(or_introl eq_refl)) I)(proj1 M)Run).
- intros q Hq;unfold heap_ptr_at in Hq,Hp;rewrite Hp in Hq;injection Hq as <-.
destruct(returning_marked_heap_floor clear_storage s t (w2n h) ret (proj1 M) eq_refl eq_refl eq_refl
(ex_intro _ h(conj Hp(conj(N.le_refl _)Lim))) Run)as(top & Top & Grow & _).
exists top;exact(conj Top Grow).
- intros a L U;exact(Early a(conj L U)).
Qed.

Theorem packet_query input ctxt initial k caller (s t:S) key ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start message_continuation caller ->
reached receipt_prefix caller query s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->
Pk s ->has_word s(strlit "addr")key ->Key s key ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Proof.
intros D start Root At U Saved Run Time Work P Addr K.
pose proof(receipt_lookup_source start caller s(evaluate_decls_functions _ guestAst initial D)Root At)as Source.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst initial D:code start=guest_table) _ _ Source)as Code.
pose proof P as((RM & Ix & Fl & Lk) & Own & _ & _ & Place).
pose proof Layout as(_ & _ & _ & _ & _ & Sponge & _).
assert(Kind:account_key_phase true s tx key /\account_block_key s bs key \/
table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key).
{ destruct(packet_key_cases bs tx msg fence first s key K)as[H|(Hi & Fit)].
- right;exact(packet_key_resident O ws item bs pl rows n bo arr tx log buf msg fence first s key P H).
- left;split;[left;exact(conj(proj1 Ix)(conj Hi Fit))|left;exact(conj(proj2 Ix)(conj Hi Fit))]. }
assert(Next:indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first).
{ destruct(packet_key_cases bs tx msg fence first s key K)as[H|Hi].
- destruct(packet_key_resident O ws item bs pl rows n bo arr tx log buf msg fence first s key P H)as(Kt & Kb).
destruct(indexed_credit_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Source U Saved Run Time Sponge key Kt Kb Addr RM
(packet_key_index O ws item bs pl rows n bo arr tx log buf msg fence first s key P H Addr))as(RM' & Ix' & Fl' & Lk' & _).
exact(conj RM'(conj Ix'(conj Fl' Lk'))).
- exact(Qrf.returning_initialized_indexed_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key
D Source U Saved Time(proj1 P)Sponge Addr(or_intror Hi)Run). }
pose proof(history_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Source U Saved Run Time Sponge key Kind Addr RM)as Move.
destruct(receipt_optional_cache input ctxt initial k caller s t ret lower ws item _ bs pl rows n bo arr tx log builder msg fence first
D Root At U Saved Run Time Work Sponge key Kind Addr
(packet_prefix O ws item bs pl rows n bo arr tx log buf msg fence first s Layout P) Place)as(Place' & Live' & _).
split.
2:{ assert(BsKey:w2n bs+80<=w2n(block_key_address bs)).
{ apply block_key_above_record;pose proof RM as(hq & _ & _ & _ & _ & _ & Cap & B1 & B2 & B3 & B4 & B5 & _);lia. }
intros X R;destruct(Move X R)as(R2 & Still);split;[exact R2|].
intros b len I (_ & Hi) p Cell;apply Still;split;[unfold contained_word in Cell;lia|exists b,len;exact(conj I Cell)]. }
refine(conj Next(conj(proj1(Move O Own))(conj _(conj Live' Place')))).
destruct P as(_ & _ & (J & Cap & Sk) & _).
assert(Names:forall g,List.In g name_keys ->FLOOKUP(globals t)g=FLOOKUP(globals s)g)
by(intros g I;exact(name_key_run query s t _ g I (name_key_safe _ g (or_intror(or_intror eq_refl)) I)Code Run)).
unfold packet_names,sk_key in *;rewrite !Names by(cbn;tauto);auto.
Qed.
End Calls.
End Q5Y.

Module Qaaq.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qbe Qa3.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y QaD.
Import Q6b QalL QbX9 Qa2 Qb0 Qlw QPs Qof Qpg QbK.
Local Fixpoint nodes(p:prog 64):nat:=match p with Seq a b|If _ a b=>Datatypes.S(nodes a+nodes b)%nat
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>Datatypes.S(nodes b)|_=>O end.
Section Sites.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.

 
Definition set_operands (s:S):=
exists hp o row r key value,heap_ptr_at s hp /\List.In row(owner_rows o) /\
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) /\
truncate_row s hp r /\receipt_set_key r hp key /\
has_word s(strlit "t")(table_address r) /\has_word s(strlit "key")key /\has_word s(strlit "value")value.
Definition delete_operands (s:S):=exists tab,gas_cell s tx 32=Word tab /\has_word s(strlit "t")tab.

 
Lemma packet_read_rows (s:S) key:Pk s ->Key s key ->
(exists hp r,heap_ptr_at s hp /\leaf_table_slot s tx 8(table_address r) /\truncate_row s hp r /\table_bytes r=20 /\receipt_set_key r hp key) /\
(exists hp r,heap_ptr_at s hp /\leaf_table_slot s bs 72(table_address r) /\truncate_row s hp r /\table_bytes r=20 /\receipt_set_key r hp key).
Proof.
intros P K;destruct(packet_key_cases bs tx msg fence first s key K)as[H|H].
- destruct(packet_key_resident O ws item bs pl rows n bo arr tx log buf msg fence first s key P H)
as((h1 & r1 & H1 & S1 & R1 & B1 & Q1) & (h2 & r2 & H2 & S2 & R2 & B2 & Q2)).
split;[exists h1,r1|exists h2,r2];(split;[assumption|split;[assumption|split;[assumption|split;[assumption|right;assumption]]]]).
- destruct(proj1(proj2(proj1 P)))as((h1 & r1 & H1 & S1 & R1 & B1) & (h2 & r2 & H2 & S2 & R2 & B2)).
split;[exists h1,r1|exists h2,r2];(split;[assumption|split;[assumption|split;[assumption|split;[assumption|]]]]);
left;right;[rewrite B1|rewrite B2];exact H.
Qed.

Lemma mark_set_operands (s:S) key value tab:
Pk s ->Key s key ->(gas_cell s tx 8=Word tab \/gas_cell s bs 72=Word tab) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->set_operands s.
Proof.
intros P K Field T Ky V.
destruct(packet_read_rows s key P K)
as((h1 & r1 & H1 & (_ & S1) & R1 & _ & Q1) & (h2 & r2 & H2 & (_ & S2) & R2 & _ & Q2)).
destruct Field as[F|F].
- change(gas_cell s tx 8=Word(table_address r1))in S1;rewrite S1 in F;injection F as <-.
exists h1,transaction_fields,(Build_record_table 8 20 24 32),r1,key,value.
split;[exact H1|split;[left;reflexivity|split;[exact S1|split;[exact R1|split;[exact Q1|exact(conj T(conj Ky V))]]]]].
- change(gas_cell s bs 72=Word(table_address r2))in S2;rewrite S2 in F;injection F as <-.
exists h2,block_fields,account_index_table,r2,key,value.
split;[exact H2|split;[apply in_or_app;right;left;reflexivity|split;[exact S2|split;[exact R2|split;[exact Q2|exact(conj T(conj Ky V))]]]]].
Qed.

Lemma packet_account_row (s:S) key:Pk s ->Key s key ->
exists hp r,heap_ptr_at s hp /\gas_cell s tx 16=Word(table_address r) /\truncate_row s hp r /\table_bytes r=20 /\receipt_set_key r hp key.
Proof.
intros P K;pose proof(proj1 P)as(RM & _ & Floor & Links).
assert(In2:List.In(Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
destruct(Links _ In2)as(hp & r & Hp & Slot & Row).
change(gas_cell s tx 16=Word(table_address r))in Slot.
pose proof RM as(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & Group & _).
assert(Width:table_bytes r=20).
{ destruct(row_binding_member s tx tx_rows fresh _ Fresh In2)as(pre & actual & post & Ord & (Slot2 & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual I))as Ready.
assert(Eq:r=actual).
{ apply(reusable_address_unique s hp h r actual(proj1 Row)Ready).
pose proof(proj2 Slot2)as B;change(gas_cell s tx 16=Word(table_address actual))in B;rewrite Slot in B;now injection B. }
rewrite Eq;exact Bytes. }
exists hp,r;split;[exact Hp|split;[exact Slot|split;[exact Row|split;[exact Width|]]]].
destruct(packet_key_cases bs tx msg fence first s key K)as[L|L];[|left;right;rewrite Width;exact L].
right;set(z:=set_locals(locals s|+(strlit "addr",ValWord key))s).
assert(Pz:Pk z)by exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first s z eq_refl eq_refl eq_refl P).
assert(Kz:heap_key bs tx msg fence first z key)by(destruct L as[L|(Al & owns & RO & Own)];[now left|right;split;[exact Al|exists owns;exact(conj(owning_data_same s z bs tx msg fence first owns RO eq_refl eq_refl eq_refl)Own)]]).
assert(Az:has_word z(strlit "addr")key)by(unfold has_word,z;change(FLOOKUP(locals s|+(strlit "addr",ValWord key))(strlit "addr")=Some(ValWord key));rewrite FLOOKUP_UPDATE;reflexivity).
destruct(packet_key_index O ws item bs pl rows n bo arr tx log buf msg fence first z key Pz Kz Az)
as(_ & _ & _ & hq & q & Hq & SlotQ & RowQ & Query).
change(heap_ptr_at s hq)in Hq;change(gas_cell s tx 16=Word(table_address q))in SlotQ.
unfold heap_ptr_at in Hq,Hp;rewrite Hp in Hq;injection Hq as <-.
assert(Eq:r=q).
{ apply(reusable_address_unique s hp hp r q(proj1 Row)(proj1(truncate_row_data z s hp q eq_refl eq_refl eq_refl RowQ))).
rewrite Slot in SlotQ;now injection SlotQ. }
rewrite Eq;exact Query.
Qed.

Lemma account_set_operands (s:S) key value tab:
Pk s ->Key s key ->gas_cell s tx 16=Word tab ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->set_operands s.
Proof.
intros P K Field T Ky V;destruct(packet_account_row s key P K)as(hp & r & Hp & Slot & Row & _ & Query).
rewrite Slot in Field;injection Field as <-.
exists hp,transaction_fields,(Build_record_table 16 20 24 32),r,key,value.
split;[exact Hp|]. split;[right;left;reflexivity|]. split;[exact Slot|].
split;[exact Row|split;[exact Query|exact(conj T(conj Ky V))]].
Qed.

Lemma storage_set_operands (s:S) value tab:
Pk s ->gas_cell s tx 24=Word tab ->has_word s(strlit "t")tab ->
has_word s(strlit "key")(block_key_address bs) ->has_word s(strlit "value")value ->set_operands s.
Proof.
intros P Field T Ky V;pose proof(proj1 P)as(RM & _ & Floor & Links).
assert(In3:List.In(Build_record_table 24 52 56 32)tx_rows)by(right;right;left;reflexivity).
destruct(Links _ In3)as(hp & r & Hp & Slot & Row).
pose proof(Floor _ _ In3 Slot)as Above.
change(gas_cell s tx 24=Word(table_address r))in Slot.
rewrite Slot in Field;injection Field as <-.
pose proof RM as(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & Group & _).
assert(Width:table_bytes r=52).
{ destruct(row_binding_member s tx tx_rows fresh _ Fresh In3)as(pre & actual & post & Ord & (Slot2 & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual I))as Ready.
assert(Eq:r=actual).
{ apply(reusable_address_unique s hp h r actual(proj1 Row)Ready).
pose proof(proj2 Slot2)as B;change(gas_cell s tx 24=Word(table_address actual))in B;rewrite Slot in B;now injection B. }
rewrite Eq;exact Bytes. }
exists hp,transaction_fields,(Build_record_table 24 52 56 32),r,(block_key_address bs),value.
split;[exact Hp|]. split;[exact In3|]. split;[exact Slot|]. split;[exact Row|].
split;[|exact(conj T(conj Ky V))].
left;left;left;rewrite Width;destruct Layout as((_ & Hi) & _);lia.
Qed.






End Sites.
End Qaaq.

Module Q8K.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QaM Qay Qbc Qbq.
Import QcR Qbt QaSC QeX Qag Qan Qa5.
Import Qbg QQ Qab Qaa QasV.
Open Scope N_scope.
Local Opaque evaluate.

 
Section Check.
Variables (mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee nested:funname->bool).
Fixpoint nested_check(p:prog 64):bool:=
if excludes_site mark allow p then true else negb(mark p) &&match p with
|Dec _ _ _ b=>nested_check b
|Seq a b=>nested_check a &&nested_check b &&(excludes_site mark allow b ||invariant_check leaf callee a)
|If _ a b=>nested_check a &&nested_check b
|While _ b=>nested_check b &&ordinary_with_bytes b &&invariant_check leaf callee b
|DecCall _ _ f _ b=>(allow f ||nested f) &&(excludes_site mark allow b ||callee f) &&nested_check b
|Call(Some(_,None))f _=>allow f ||nested f
|_=>false end.

Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(Site:prog 64->state 64 F->Prop).
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.

Section Raw.
Variable L:state 64 F->Prop.
Hypothesis same:forall s t,memory_globals t=memory_globals s ->L s ->L t.
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start L p.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->preserves_invocation root start L p f args.
Hypothesis inner:forall p u f args body ls rt,nested f=true ->calls_here p f args ->
reached root start p u ->QJ.entry_call u f args body ls rt ->L u ->
forall q t,reached body(set_locals ls(dec_clock u))q t ->mark q=true ->Site q t.


End Raw.

Hypothesis transfer:
forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis mapped_start:mapped start.
Hypothesis leaves:forall q,leaf q=true ->preserves_phrase root start P q.
Hypothesis calls:forall q f args,callee f=true ->calls_here q f args ->preserves_invocation root start P q f args.
Hypothesis inner:forall p u f args body ls rt,nested f=true ->calls_here p f args ->
reached root start p u ->QJ.entry_call u f args body ls rt ->P u ->
forall q t,reached body(set_locals ls(dec_clock u))q t ->mark q=true ->Site q t.



End Check.

 
Definition broken(r:option(result 64)):Prop:=r=Some Error \/r=Some TimeOut.
Local Ltac resume_entry H :=
destruct H as (vs & Args & Lookup & Nonzero);
rewrite Args, Lookup, (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
Lemma child_broken {F} p (s:state 64 F) q u:
child_run p s q u ->broken(fst(evaluate(q,u))) ->broken(fst(evaluate(p,s))).
Proof.
intros Edge Bad;destruct Edge;
rewrite (evaluate_eqn _) at 1; cbn [evaluate_body]; try rewrite fix_clock_evaluate.
- rewrite H, (proj2 (bool_decide_spec _) H0).
change (set_var x val s) with (set_locals (locals s |+ (x,val)) s) in Bad.
destruct (evaluate (p,set_locals (locals s |+ (x,val)) s));exact Bad.
- destruct (evaluate (p,s)) as [[res|] next];[exact Bad|destruct Bad;discriminate].
- rewrite H;exact Bad.
- rewrite H. cbn [ValWord]. destruct (negb _);exact Bad.
- resume_entry H.
destruct (evaluate (body,set_locals ls (dec_clock s))) as [[res|] next];
[|destruct Bad;discriminate].
destruct Bad as[E|E];cbn[fst]in E;injection E as ->;[now left|now right].
- resume_entry H.
destruct (evaluate (body,set_locals ls (dec_clock s))) as [[res|] next];
[|destruct Bad;discriminate].
destruct Bad as[E|E];cbn[fst]in E;injection E as ->;[now left|now right].
- rewrite H. cbn [ValWord]. assert (Nonzero : bool_decide (w = n2w 0) = false).
{ destruct (bool_decide _) eqn:Zero; [apply bool_decide_spec in Zero; contradiction|reflexivity]. }
rewrite Nonzero, (proj2 (N.eqb_neq _ _) H1);cbn [negb].
destruct (evaluate (p,dec_clock s)) as [[res|] next];[|destruct Bad;discriminate].
destruct Bad as[E|E];cbn[fst]in E;injection E as ->;[now left|now right].
- rewrite H. cbn [ValWord]. assert (Nonzero : bool_decide (w = n2w 0) = false).
{ destruct (bool_decide _) eqn:Zero; [apply bool_decide_spec in Zero; contradiction|reflexivity]. }
rewrite Nonzero, (proj2 (N.eqb_neq _ _) H1);cbn [negb].
rewrite H2. destruct H3 as [->| ->]; exact Bad.
- resume_entry H. rewrite H0.
rewrite (proj2 (bool_decide_spec _) eq_refl), H1.
rewrite (proj2 (bool_decide_spec _) H2), H3. exact Bad.
- resume_entry H. rewrite H0.
rewrite (proj2 (bool_decide_spec _) H1), (proj2 (bool_decide_spec _) H2).
destruct (evaluate (q,_)) as [rr finish];exact Bad.
Qed.

Lemma reached_broken {F} root(start:state 64 F) p s:reached root start p s ->
broken(fst(evaluate(p,s))) ->broken(fst(evaluate(root,start))).
Proof. induction 1;[auto|intro B;exact(IHreached(child_broken _ _ _ _ H0 B))]. Qed.

 
Theorem called_body_finishes {F} root(start:state 64 F) p u f args body ls rt:
~broken(fst(evaluate(root,start))) ->reached root start p u ->calls_here p f args ->
QJ.entry_call u f args body ls rt ->
exists r t,evaluate(body,set_locals ls(dec_clock u))=(Some r,t) /\
((exists v,r=panSem.Return v) \/(exists tag v,r=Exception tag v) \/exists e,r=FinalFFI e).
Proof.
intros Good At Here Enter.
assert(Fine:~broken(fst(evaluate(p,u))))by(intro B;exact(Good(reached_broken _ _ _ _ At B))).
destruct(evaluate(body,set_locals ls(dec_clock u)))as[r t]eqn:Run.
destruct r as[r|].
2:{ exfalso;apply Fine;left.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;
resume_entry Enter;rewrite Run;reflexivity. }
exists r,t;split;[reflexivity|].
destruct r;eauto;exfalso;apply Fine.
all:destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;
resume_entry Enter;rewrite Run;first[left;reflexivity|right;reflexivity].
Qed.
End Q8K.

Module QaaL.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qcz QbbU QaA Qbp Qbn Q0v Qeu Qbd Qdb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K.
Import Qfw QT6 QRU QWj Qhq QaGh Qbad QBz Qg4 QaVM QFK Qay Qbc QcM Qid QbA Qa9.
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation jdel:=(function_body guestFn_jdel).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation deleter:=(function_body guestFn_htab_del).
Definition deleter_header (p:prog 64) :=
match p with Dec a One _ (Dec b One _ (DecCall k One f _ (Seq _ (Dec _ One _ _)))) =>
bool_decide(a=strlit "klen" /\ b=strlit "stride" /\ k=strlit "leaf" /\ f=strlit "htab_find_leaf")
| _=>false end.
Definition below_jset:=Eval vm_compute in call_closure 5000 [] (Qdb.callees jset).
Definition below_jdel:=Eval vm_compute in call_closure 5000 [] (Qdb.callees jdel).
Definition without (names:list funname)(f g:funname):=existsb(fun k=>bool_decide(k=g))names &&negb(bool_decide(g=f)).
Local Abbreviation outside_set:=(without below_jset(strlit "htab_set")).
Local Abbreviation outside_del:=(without below_jdel(strlit "htab_del")).
Example journal_unique_checks:
(forallb(excluded_entry setter_header outside_set)(functions guestAst)=true /\
forallb(fun f=>membc f below_jset)(Qdb.callees jset)=true /\
forallb(fun g=>forallb(fun f=>membc f below_jset)(Qdb.callees(bodyof g)))below_jset=true /\
forallb(separated setter_header outside_set)(subs jset)=true /\
forallb(fun g=>forallb(separated setter_header outside_set)(subs(bodyof g)))below_jset=true /\
setter_header setter=true) /\
(forallb(excluded_entry deleter_header outside_del)(functions guestAst)=true /\
forallb(fun f=>membc f below_jdel)(Qdb.callees jdel)=true /\
forallb(fun g=>forallb(fun f=>membc f below_jdel)(Qdb.callees(bodyof g)))below_jdel=true /\
forallb(separated deleter_header outside_del)(subs jdel)=true /\
forallb(fun g=>forallb(separated deleter_header outside_del)(subs(bodyof g)))below_jdel=true /\
deleter_header deleter=true) /\
excludes_site deleter_header outside_del delete_if_missing=true /\
outside_del(strlit "htab_get")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem jset_setter_unique {F}(en u v:state 64 F):code en=guest_table ->
reached jset en setter u ->reached jset en setter v ->u=v.
Proof.
destruct journal_unique_checks as((Closed & Cr & Cc & Sr & Sc & Mark) & _).
intros C A B;exact(unique_marked_closure setter_header outside_set Closed jset en below_jset _ u v C Cr Cc Sr Sc Mark A B).
Qed.
Theorem jdel_deleter_unique {F}(en u v:state 64 F):code en=guest_table ->
reached jdel en deleter u ->reached jdel en deleter v ->u=v.
Proof.
destruct journal_unique_checks as(_ & (Closed & Cr & Cc & Sr & Sc & Mark) & _).
intros C A B;exact(unique_marked_closure deleter_header outside_del Closed jdel en below_jdel _ u v C Cr Cc Sr Sc Mark A B).
Qed.

Section Journal.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.

 
Theorem packet_journal (s z:S) hp next count:
Pk s ->heap_ptr_at s hp ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
globals z=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord count) ->
memaddrs z=memaddrs s ->be z=be s ->journal_older_frame s z hp log ->
Pk z /\history_relocation_step log s z bs tx msg fence first /\
(forall off,off+8<=72 ->gas_cell z tx off=gas_cell s tx off).
Proof.
intros P Ptr Align Span Names Domain Byte Write.
pose proof P as((Tables & Reads & Floor & Links) & Own & _ & (h & Hp & _) & _).
pose proof Layout as(_ & _ & Before & After & _).
assert(Eh:h=hp)by(unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr).
subst h.
assert(Stop:heap_ptr_at z next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp next Tables Reads Ptr Stop Align Span Before After BG TG Domain Byte Write)as(TablesZ & ReadsZ).
assert(Region:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp next log journal_bytes Tables Ptr Stop (proj1 Span)Region After Domain Byte
(fun addr Low Away=>Write addr Low ltac:(lia)))as(Cells & RowFrame).
pose proof(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp next Tables Ptr Stop Align Span Before After BG TG Domain Byte Write)as Step.
split;[|split;[exact Step|exact Cells]].
refine(packet_advance O ws item bs pl rows n bo arr tx log buf msg fence first Layout s z P
(conj TablesZ(conj ReadsZ(conj _ (fun spec I=>RowFrame spec I(Links spec I)))))
(proj1(Step O Own)) _ Domain Byte _ _
(history_words O ws item bs pl rows n bo arr tx log buf msg fence first Layout s z P Step)).
- apply(transaction_field_floor_frame s z tx Floor);intros spec I.
apply Cells;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate.
- intros k I;rewrite Names,!FLOOKUP_UPDATE;cbn[name_keys List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity.
- intros q Hq;unfold heap_ptr_at in Hq,Hp;rewrite Hp in Hq;injection Hq as <-;exists next;exact(conj Stop(proj1 Span)).
- intros a L U;apply Write;[|lia].
pose proof Tables as(h2 & _ & _ & _ & Hp2 & _ & _ & B1 & B2 & B3 & B4 & B5 & _).
unfold heap_ptr_at in Hp,Hp2;rewrite Hp in Hp2;injection Hp2 as <-;lia.
Qed.

Theorem jset_setter_state (s t z:S) tab key value ret:
mapped s ->Pk s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->reached jset s setter z ->
Pk z /\history_relocation_step log s z bs tx msg fence first /\
(forall off,off+8<=72 ->gas_cell z tx off=gas_cell s tx off) /\
has_word z(strlit "t")tab /\has_word z(strlit "key")key /\has_word z(strlit "value")value.
Proof.
intros M P T K V Run At.
pose proof P as(_ & _ & (J & Cap & _) & (hp & Hp & _ & Lim & _) & _).
pose proof Layout as(_ & _ & Before & After & _).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret M Hp Lim ltac:(pose proof(w2n_lt tx);lia) J Cap T K V (reached_root _ _)Run)
as(en & fin & rv & next & count & Seen & _ & _ & _ & Tz & Kz & Vz & Al & Span & _ & Names & Dom & Byte & Write).
pose proof(jset_setter_unique s z en (proj1 M)At Seen)as ->.
destruct(packet_journal s en hp next _ P Hp Al Span Names Dom Byte (fun a Low Away=>Write a(or_introl Low)Away))as(A & B & C).
exact(conj A(conj B(conj C(conj Tz(conj Kz Vz))))).
Qed.

Theorem jdel_deleter_state (s t z:S) tab key ret:
mapped s ->Pk s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
evaluate(jdel,s)=(Some(panSem.Return ret),t) ->reached jdel s deleter z ->
Pk z /\history_relocation_step log s z bs tx msg fence first /\
(forall off,off+8<=72 ->gas_cell z tx off=gas_cell s tx off) /\has_word z(strlit "t")tab.
Proof.
intros M P T K Run At.
pose proof P as(_ & _ & (J & Cap & _) & (hp & Hp & _ & Lim & _) & _).
pose proof Layout as(_ & _ & Before & After & _).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct journal_unique_checks as(_ & (Closed & _ & _ & _ & _ & Mark) & Early & Getter).
pose proof(reached_root jdel s)as Root.
rewrite journal_delete_shape in Run,Root.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Root Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
rewrite <-journal_delete_shape in Next.
pose proof(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get)as Shape.
destruct(shaped_pair v Shape)as(x & y & ->).
pose proof L as L0.
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Get M).
assert(G:globals b=globals s)by exact Gl.
 
assert(Work:evaluate(delete_if_missing,b)=(None,b) /\evaluate(journal_delete_work,b)=(Some(panSem.Return ret),last)).
{ assert(Inside:reached(Seq delete_if_missing journal_delete_work)b deleter z).
{ pose proof At as At';rewrite journal_delete_shape in At'.
destruct(reach_first _ _ _ _ At')as[(Bad & _)|(q & u & Edge & Tail)].
{ exfalso;apply(f_equal deleter_header)in Bad;rewrite Mark in Bad;vm_compute in Bad;discriminate Bad. }
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body deleter_header outside_del Closed _ _ _ _ _ _ (proj1 M) E Getter)as Off end.
pose proof(excluded_reach deleter_header outside_del Closed _ _ _ _ (proj1 M:code (set_locals _ (dec_clock s))=guest_table) Off Tail);congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Ev:evaluate(?p2,set_locals ?l2 (dec_clock s))=(Some(panSem.Return ?w),?m) |- _=>
lazymatch type of Tail with context[m]=>idtac end;
destruct E as(vs' & Args' & L' & _);rewrite Args in Args';injection Args' as <-;
rewrite L0 in L';injection L' as Eb El _;rewrite <-Eb,<-El,Get in Ev;injection Ev as Ew Em;rewrite <-Ew,<-Em in Tail end.
exact Tail. }
destruct(reach_first _ _ _ _ Inside)as[(Bad & _)|(q & u & Edge & Tail)].
{ exfalso;apply(f_equal deleter_header)in Bad;rewrite Mark in Bad;vm_compute in Bad;discriminate Bad. }
inversion Edge;subst.
{ pose proof(excluded_reach deleter_header outside_del Closed _ _ _ _ (proj1 Mb) Early Tail);congruence. }
match goal with E:evaluate(delete_if_missing,b)=(None,?w) |- _=>rename E into Pass;
assert(Eq:w=b) end.
{ clear -Pass;rewrite evaluate_eqn in Pass;cbn [delete_if_missing evaluate_body]in Pass;destruct(eval b no_old_leaf)as[[[test]| |]|]in Pass;try discriminate Pass;destruct(negb _)in Pass;rewrite evaluate_eqn in Pass;cbn [evaluate_body eval]in Pass;try congruence;destruct(_<=?_)in Pass;congruence. }
subst u;split;[exact Pass|].
rewrite evaluate_eqn in Body;cbn [evaluate_body]in Body;rewrite fix_clock_evaluate,Pass in Body;exact Body. }
destruct Work as(Pass & Work).
assert(Visit:reached jdel s journal_delete_work b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Pass]).
destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & m & Nm & Room).
assert(Path:reached jdel s delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Lb:forall k,List.In k[strlit "t";strlit "key"] ->FLOOKUP(locals b)k=FLOOKUP(locals s)k).
{ intros k [<-|[<-|[]]];unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Tb:has_word b(strlit "t")tab)by(unfold has_word;rewrite Lb by(left;reflexivity);exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(delete_before_increment_frame jdel s b last hp log m tab (Word x)(Word y) ret Mb ltac:(unfold heap_ptr_at;rewrite G;exact Hp) Lim ltac:(rewrite G;exact J) Nm Room Bound Tb Old Path Tail)
as(c & fin & next & Seen & Pub & Last & _ & Al & Range & Names & Domain & Byte & Protect & Locals).
destruct(returning_sequence journal_increment (Seq journal_delete_call(panLang.Return(panLang.Const(n2w 0))))c fin ret eq_refl Pub)as(w & Inc & Rest).
assert(Nz:FLOOKUP(globals c)(strlit "journal_n")=Some(ValWord m))by(rewrite Names,FLOOKUP_UPDATE;exact Nm).
assert(E:w=set_global(strlit "journal_n")(ValWord(m+n2w 1)%w) c).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval c(Op asm.Add[Var Global(strlit "journal_n");panLang.Const(n2w 1)])=Some(ValWord(m+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst w;set(w:=set_global(strlit "journal_n")(ValWord(m+n2w 1)%w) c)in *.
assert(AtCall:reached jdel s journal_delete_call w)by(eapply reached_child;[eapply reached_child;[exact Seen|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_delete_call _ w fin ret eq_refl Rest)as(after & Call & Fin).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs2 & pc2 & ls2 & rt2 & rv2 & fin2 & Args2 & Look2 & Ev2 & _ & _).
assert(ArgsEq:vs2=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;change(locals w)with(locals c)in Args2.
rewrite(Locals _ (or_introl eq_refl)),(Locals _ (or_intror(or_introl eq_refl))),!Lb in Args2 by(cbn;tauto).
unfold has_word in T,K;rewrite T,K in Args2;now injection Args2. }
subst vs2.
assert(Cw:code w=guest_table)by exact(path_code _ _ (proj1 M) _ _ AtCall).
assert(Fn:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(deleter,One)))by(vm_compute;reflexivity).
pose proof Look2 as LL;unfold lookup_code in LL;rewrite Cw,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev2 with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached jdel s deleter en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key];split;[exact Args2|split;[exact Look2|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
pose proof(jdel_deleter_unique s z en (proj1 M)At SiteEn)as ->.
destruct(evaluate_invariants _ _ _ _ Get)as(D & _ & Bb & _).
destruct(packet_journal s en hp next (m+n2w 1)%w P Hp Al Range)as(A & B & C).
- change(globals c |+(strlit "journal_n",ValWord(m+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(m+n2w 1)%w));now rewrite Names,G.
- change(memaddrs c=memaddrs s);rewrite Domain;exact D.
- change(be c=be s);rewrite Byte;exact Bb.
- intros a Low Away;change(memory c a=memory s a);rewrite(Protect a(or_introl Low)Away);exact(f_equal(fun m=>m a)Mem).
- exact(conj A(conj B(conj C eq_refl))).
Qed.
End Journal.
End QaaL.

Module QdzC.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qaw QY QT QU QQ QgW QhW QaD QaH QbGY Qcxq QBQ QbVP Qhr Qam Qar QaJ Qad Qgy QaR Qb0 Qae.

Open Scope N_scope.

Local Lemma field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_indexed_nonread_transaction_set {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->record_offset spec<>8 ->
gas_cell s tx(record_offset spec)=Word(table_address row) ->
truncate_row s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp row key ->mapped s ->has_word s(strlit "t")(table_address row) ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R (Tables & Indexes & Floor & Links)Member Other Slot Row Ptr Align Limit Safe Map T K V Run.
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address q) ->truncate_row s hp q ->
apart_from(message_table_regions bs pl rows n bo arr tx log builder fence first)q ->
apart_from(instance_segments q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(runtime_transaction_read_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec row Tables Ptr Member Other Slot (proj1 Row)base off q Which ReadSlot ReadRow). }
destruct(runtime_key_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec row hp key value ret Tables Member Slot Row Ptr Align Limit Safe Indexes Keep Map T K V Run)
as(Ready & Reads).
destruct(returning_transaction_key_set_keeps_fields_and_regions s t bs pl rows n bo arr tx log builder msg fence first
hp spec row key value ret Tables Member Slot Row Ptr Align Limit Safe Map T K V Run)
as(_ & Fields & Linked & Frame).
split;[|exact Frame].
split;[exact Ready|split;[exact Reads|split]].
- apply(transaction_field_floor_frame s t tx Floor);intros peer In;exact(Fields _ (field_fits peer In)).
- intros peer In;exact(Linked peer In(or_intror(Links peer In))).
Qed.
End QdzC.

Module Qaar.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL.
Import QbX9 QdzC Qckm QcPj.
Import Qhq QPs Qxz QJn Qdq QjZ Qb5G QbmI Qb0 Qa3 Qg4.
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Example name_keys_marks:
forallb(fun k=>keeps_key k after_init_name setter && keeps_key k after_init_name jset && keeps_key k after_init_name record_read)name_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma name_mark_safe p k:p=setter \/p=jset \/p=record_read ->List.In k name_keys ->keeps_key k after_init_name p=true.
Proof.
intros P I;pose proof name_keys_marks as All;rewrite List.forallb_forall in All.
pose proof(All k I)as A;repeat rewrite Bool.andb_true_iff in A;destruct A as((A & B) & C).
destruct P as[->|[->| ->]];assumption.
Qed.

 
Theorem resident_set_reservation {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret X:
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first X ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->receipt_set_key r hp key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first X /\
(exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop) /\
(forall b len a,base b len \/X b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros base RM RX Member Field Row H Q M T K V Run.
pose proof RM as(h & _ & _ & _ & Ptr & Al & Cap & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Both.
set(U:=fun b len=>base b len \/X b len)in *.
assert(BsR:U bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:U tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:U fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Q as[Q|Q].
{ destruct(owning_supported_set s t bs pl rows n bo arr tx log builder msg fence first U o row r hp key value ret
Both BsR TxR MsgR Member Field Row H Al Cap Q M T K V Run)as(stop & target & Next & (Grow & _) & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first U X(fun b len I=>or_intror I)Post)|].
split;[exists stop;exact(conj Next Grow)|exact Keep]. }
destruct(owning_read_set_result s t bs pl rows n bo arr tx log builder msg fence first U o row r hp key value ret
(fun _ _=>True) Both BsR TxR MsgR Member Field Row H Al Cap (fun _ _=>Logic.I)
ltac:(destruct(resident_query_truncate_result s t hp r key value ret Row H Al Cap Q M T K V Run)
as[Same|(ns & ord & ht & Ht & Aligned & Moved)];
[now left|right;exists ns,ord,ht;exact(conj Ht(conj Aligned(conj Moved Logic.I)))]) M T K V Run)
as(stop & target & Next & (Grow & _) & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first U X(fun b len I=>or_intror I)Post)|].
split;[exists stop;exact(conj Next Grow)|exact Keep].
Qed.

Section Marks.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.

Lemma packet_set (s t:S) o row r hp key value ret:
Pk s ->List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->receipt_set_key r hp key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first ->
Pk t /\history_relocation_step log s t bs tx msg fence first.
Proof.
intros P Member Field Row H Q M T K V Run Next.
pose proof P as((RM & _) & Own & _).
pose proof(resident_set_reservation s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret)as Any.
cbv zeta in Any.
assert(Pass:history_relocation_step log s t bs tx msg fence first)
by(intros X RX;destruct(Any X RM RX Member Field Row H Q M T K V Run)as(A1 & _ & A2);exact(conj A1(fun b len I _ a Cell=>A2 b len a(or_intror I)Cell))).
split;[|exact Pass].
destruct(Any O RM Own Member Field Row H Q M T K V Run)as(OwnT & (stop & Stop & Grow) & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(packet_advance O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t P Next OwnT _ Dom Byte _ _ _).
- intros k I;exact(name_key_run setter s t _ k I (name_mark_safe _ k (or_introl eq_refl) I)(proj1 M)Run).
- intros q Hq;unfold heap_ptr_at in Hq,H;rewrite H in Hq;injection Hq as <-;exists stop;exact(conj Stop Grow).
- intros a L U.
assert(P88:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
apply(Keep _ _ a(or_introl P88));unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a I _ Cell.
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & Sub).
exact(Keep b len a(or_intror(Sub b len(or_intror(or_intror I))))Cell).
Qed.

Theorem packet_jset (s t:S) key value ret:
mapped s ->Pk s ->Key s key ->(exists tab,gas_cell s tx 16=Word tab /\has_word s(strlit "t")tab) ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P K (tab & Field & T) Ky V Run.
pose proof P as(_ & _ & (J & Cap & _) & (hp & Hp & _ & Lim & _) & _).
pose proof Layout as(_ & _ & Before & After & _).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret M Hp Lim ltac:(pose proof(w2n_lt tx);lia) J Cap T Ky V (reached_root _ _)Run)
as(en & fin & rv & next & count & Seen & Body & End & _ & _ & _ & _ & _ & _ & _ & _).
destruct(jset_setter_state O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t en tab key value ret M P T Ky V Run Seen)
as(Pe & Pass & Cells & Te & Ke & Ve).
pose proof(path_mapped _ _ _ _ M Seen)as Me.
assert(Fe:gas_cell en tx 16=Word tab)by(rewrite Cells by lia;exact Field).
pose proof(packet_key_keep bs tx log msg fence first s en key Pass K)as Kk.
destruct(packet_account_row O ws item bs pl rows n bo arr tx log buf msg fence first en key Pe Kk)as(h & r & Hr & Slot & RowE & Width & Query).
rewrite Slot in Fe;injection Fe as <-.
pose proof(proj1 Pe)as Tables.
pose proof(proj1 Tables)as(h2 & _ & _ & _ & Hp2 & Al2 & Cap2 & _).
unfold heap_ptr_at in Hr,Hp2;rewrite Hr in Hp2;injection Hp2 as <-.
assert(In16:List.In(Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
assert(Next:indexed_transfer_tables fin bs pl rows n bo arr tx log builder msg fence first).
{ destruct Query as[Query|Query].
- exact(proj1(returning_indexed_nonread_transaction_set en fin bs pl rows n bo arr tx log builder msg fence first h _ r key value rv
Tables In16 ltac:(cbn;lia) Slot RowE Hr Al2 Cap2 (or_introl Query) Me Te Ke Ve Body)).
- exact(proj1(resident_nonread_set en fin bs pl rows n bo arr tx log builder msg fence first h _ r key value rv
Tables In16 ltac:(cbn;lia) Slot RowE Hr Al2 Cap2 Query Me Te Ke Ve Body)). }
destruct(packet_set en fin transaction_fields _ r h key value rv Pe In16 Slot RowE Hr Query Me Te Ke Ve Body Next)as(Pf & Pass2).
split;[exact(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first fin t End Pf)|].
exact(history_relocation_trans log s en t bs tx msg fence first Pass(history_relocation_trans log en fin t bs tx msg fence first Pass2(history_relocation_frame log fin t bs tx msg fence first End))).
Qed.

Theorem packet_tx_mark (s t:S) key:
mapped s ->Pk s ->Key s key ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P K A Run;pose proof P as(Tables & _);pose proof Tables as(RM & _).
assert(Tail:read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec)).
{ destruct(packet_key_cases bs tx msg fence first s key K)as[L|L].
- destruct(packet_key_resident O ws item bs pl rows n bo arr tx log buf msg fence first s key P L)as(Q & _).
pose proof(packet_key_index O ws item bs pl rows n bo arr tx log buf msg fence first s key P L A)as Ix.
destruct(credit_tx_mark s t bs pl rows n bo arr tx log builder msg fence first key key RM M Q A Run Ix)as(Ix' & Fl' & Lk' & _).
exact(conj Ix'(conj Fl' Lk')).
- refine(proj2(proj1(indexed_transaction_account_mark_with_frame s t bs pl rows n bo arr tx log builder msg fence first key
M Tables A _ Run))).
intros h row _ _ _ Size;left;right;rewrite Size;exact L. }
destruct Tail as(Ix' & Fl' & Lk').
destruct(packet_read_rows O ws item bs pl rows n bo arr tx log buf msg fence first s key P K)as((h & r & H & Slot & Row & _ & Query) & _).
destruct(packet_pointers O ws item bs pl rows n bo arr tx log buf msg fence first s P)as(_ & Ts).
destruct(returning_mark_read s t 8 "addr" tx (table_address r) key (proj1 M) Ts Slot A Run)
as(en & fin & ret & T & Ky & V & Entry & Body & Exit).
assert(Me:mapped en)by exact(conj(eq_trans(f_equal code Entry)(proj1 M))(eq_trans(f_equal (@memaddrs 64 _) Entry)(proj2 M))).
pose proof(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first s en Entry P)as Pe.
assert(In8:List.In(Build_record_table 8 20 24 32)tx_rows)by(left;reflexivity).
pose proof(f_equal (@memory_globals _) Entry)as De.
assert(Se:gas_cell en tx 8=Word(table_address r)).
{ pose proof(proj2 Slot)as X;change(gas_cell s tx 8=Word(table_address r))in X;rewrite <-X;exact(f_equal(fun d=>fst d(tx+n2w 8)%w)De). }
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at in *;rewrite(f_equal snd De:globals en=globals s);exact H).
pose proof(truncate_row_frame s en h r Entry Row)as Re.
assert(RMt:runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(proj1 Tables)as RMs.
exact(proj1(resident_set_reservation en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields _ r h key(n2w 1)ret _
(proj1(proj1 Pe)) (proj1(proj1 Pe)) In8 Se Re He Query Me T Ky V Body)). }
assert(Next:indexed_transfer_tables fin bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(f_equal (@memory_globals _) Exit)as D.
refine(indexed_transfer_tables_same_data t fin _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym D)(eq_sym(f_equal (@memaddrs 64 _)Exit))(eq_sym(f_equal (@be 64 _)Exit)) _).
split;[exact(owning_state_frame fin t bs tx msg fence first _ Exit RMt)|exact(conj Ix'(conj Fl' Lk'))]. }
destruct(packet_set en fin transaction_fields _ r h key(n2w 1)ret Pe In8 Se Re He Query Me T Ky V Body Next)as(Pf & Pass).
split;[exact(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first fin t Exit Pf)|].
exact(history_relocation_trans log s en t bs tx msg fence first(history_relocation_frame log s en bs tx msg fence first Entry)(history_relocation_trans log en fin t bs tx msg fence first Pass(history_relocation_frame log fin t bs tx msg fence first Exit))).
Qed.

Theorem packet_block_mark (s t:S) key ret:
mapped s ->Pk s ->Key s key ->has_word s(strlit "addr")key ->
evaluate(record_read,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P K A Run;pose proof P as(Tables & _);pose proof Tables as(RM & _).
assert(Tail:read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec)).
{ destruct(packet_key_cases bs tx msg fence first s key K)as[L|L].
- destruct(packet_key_resident O ws item bs pl rows n bo arr tx log buf msg fence first s key P L)as(_ & Q).
pose proof(packet_key_index O ws item bs pl rows n bo arr tx log buf msg fence first s key P L A)as Ix.
destruct(credit_block_mark s t bs pl rows n bo arr tx log builder msg fence first key key ret RM M Q A Run Ix)as(Ix' & Fl' & Lk' & _).
exact(conj Ix'(conj Fl' Lk')).
- refine(proj2(proj1(indexed_block_account_mark_with_frame s t bs pl rows n bo arr tx log builder msg fence first key ret
M Tables A _ Run))).
intros h row _ _ _ Size;left;right;rewrite Size;exact L. }
destruct Tail as(Ix' & Fl' & Lk').
destruct(packet_read_rows O ws item bs pl rows n bo arr tx log buf msg fence first s key P K)as(_ & (h & r & H & Slot & Row & _ & Query)).
destruct(packet_pointers O ws item bs pl rows n bo arr tx log buf msg fence first s P)as(Bs & _).
destruct(returning_block_mark s t bs (table_address r) ret (proj1 M) Bs Slot Run)
as(en & fin & rv & k & Entry & Exit & Input & T & Ky & V & Body).
assert(Ek:k=key)by(unfold has_word in A,Input;rewrite A in Input;now injection Input).
subst k.
assert(Me:mapped en)by exact(conj(eq_trans(f_equal code Entry)(proj1 M))(eq_trans(f_equal (@memaddrs 64 _) Entry)(proj2 M))).
pose proof(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first s en Entry P)as Pe.
assert(In72:List.In account_index_table(owner_rows block_fields))by(apply in_or_app;right;left;reflexivity).
pose proof(f_equal (@memory_globals _) Entry)as De.
assert(Se:gas_cell en bs 72=Word(table_address r)).
{ pose proof(proj2 Slot)as X;change(gas_cell s bs 72=Word(table_address r))in X;rewrite <-X;exact(f_equal(fun d=>fst d(bs+n2w 72)%w)De). }
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at in *;rewrite(f_equal snd De:globals en=globals s);exact H).
pose proof(truncate_row_frame s en h r Entry Row)as Re.
assert(RMt:runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first).
{ exact(proj1(resident_set_reservation en fin bs pl rows n bo arr tx log builder msg fence first block_fields account_index_table r h key(n2w 1)rv _
(proj1(proj1 Pe)) (proj1(proj1 Pe)) In72 Se Re He Query Me T Ky V Body)). }
assert(Next:indexed_transfer_tables fin bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(f_equal (@memory_globals _) Exit)as D.
refine(indexed_transfer_tables_same_data t fin _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym D)(eq_sym(f_equal (@memaddrs 64 _)Exit))(eq_sym(f_equal (@be 64 _)Exit)) _).
split;[exact(owning_state_frame fin t bs tx msg fence first _ Exit RMt)|exact(conj Ix'(conj Fl' Lk'))]. }
destruct(packet_set en fin block_fields account_index_table r h key(n2w 1)rv Pe In72 Se Re He Query Me T Ky V Body Next)as(Pf & Pass).
split;[exact(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first fin t Exit Pf)|].
exact(history_relocation_trans log s en t bs tx msg fence first(history_relocation_frame log s en bs tx msg fence first Entry)(history_relocation_trans log en fin t bs tx msg fence first Pass(history_relocation_frame log fin t bs tx msg fence first Exit))).
Qed.
End Marks.
End Qaar.

Module Qabj.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QaM Qay Qbc Qbq.
Import QcR Qbt QaSC QeX Qag Qan Qa5.
Import Qbg QQ Qab Qaa QasV.
Open Scope N_scope.
Local Opaque evaluate.
Import Q8K.
Import QcM Qi4 Qdb.
 
Definition tail_names:=Eval vm_compute in call_closure 5000 [](Qdb.callees receipt_prefix).
Fixpoint quiet_names (mark:prog 64->bool)(fuel:nat)(names:list funname):list funname:=match fuel with O=>names|S k=>
let keep:=List.filter(fun f=>excludes_site mark(fun g=>existsb(fun k=>bool_decide(k=g))names)(bodyof f))names in
if Nat.eqb(List.length keep)(List.length names)then names else quiet_names mark k keep end.
Definition handler_mark(p:prog 64):bool:=match p with Call(Some(_,Some _))_ _=>true|_=>false end.
Definition handler_free:=Eval vm_compute in quiet_names handler_mark 200 tail_names.
Definition calm f:=existsb(fun k=>bool_decide(k=f))handler_free.



Definition stopped(r:option(result 64)):Prop:=match r with
|None|Some(panSem.Return _)|Some Break|Some Continue=>False|_=>True end.
Local Ltac resume_entry H :=
destruct H as (vs & Args & Lookup & Nonzero);
rewrite Args, Lookup, (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
Lemma child_stopped {F} p (s:state 64 F) q u:handler_mark p=false ->
child_run p s q u ->stopped(fst(evaluate(q,u))) ->stopped(fst(evaluate(p,s))).
Proof.
intros Plain Edge Bad;destruct Edge;
rewrite (evaluate_eqn _) at 1; cbn [evaluate_body]; try rewrite fix_clock_evaluate.
- rewrite H, (proj2 (bool_decide_spec _) H0).
change (set_var x val s) with (set_locals (locals s |+ (x,val)) s) in Bad.
destruct (evaluate (p,set_locals (locals s |+ (x,val)) s));exact Bad.
- destruct (evaluate (p,s)) as [[res|] next];[exact Bad|destruct Bad].
- rewrite H;exact Bad.
- rewrite H. cbn [ValWord]. destruct (negb _);exact Bad.
- resume_entry H.
destruct (evaluate (body,set_locals ls (dec_clock s))) as [[res|] next];[|destruct Bad].
destruct kind as[[dst [h|]]|];[discriminate Plain| |];destruct res;try destruct Bad;exact Logic.I.
- resume_entry H.
destruct (evaluate (body,set_locals ls (dec_clock s))) as [[res|] next];[|destruct Bad].
destruct res;try destruct Bad;exact Logic.I.
- rewrite H. cbn [ValWord]. assert (Nonzero : bool_decide (w = n2w 0) = false).
{ destruct (bool_decide _) eqn:Zero; [apply bool_decide_spec in Zero; contradiction|reflexivity]. }
rewrite Nonzero, (proj2 (N.eqb_neq _ _) H1);cbn [negb].
destruct (evaluate (p,dec_clock s)) as [[res|] next];[|destruct Bad].
destruct res;try destruct Bad;exact Logic.I.
- rewrite H. cbn [ValWord]. assert (Nonzero : bool_decide (w = n2w 0) = false).
{ destruct (bool_decide _) eqn:Zero; [apply bool_decide_spec in Zero; contradiction|reflexivity]. }
rewrite Nonzero, (proj2 (N.eqb_neq _ _) H1);cbn [negb].
rewrite H2. destruct H3 as [->| ->]; exact Bad.
- discriminate Plain.
- resume_entry H. rewrite H0.
rewrite (proj2 (bool_decide_spec _) H1), (proj2 (bool_decide_spec _) H2).
destruct (evaluate (q,_)) as [rr finish];exact Bad.
Qed.




 



 
Lemma return_unstopped {F} p(s t:state 64 F) v:evaluate(p,s)=(Some(panSem.Return v),t) ->~stopped(fst(evaluate(p,s))).
Proof. intros ->;exact(fun B=>B). Qed.
Lemma none_unstopped {F} p(s t:state 64 F):evaluate(p,s)=(None,t) ->~stopped(fst(evaluate(p,s))).
Proof. intros ->;exact(fun B=>B). Qed.
End Qabj.

Module Qaac.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QaM Qay Qbc Qbq.
Import QcR Qbt QaSC QeX Qag Qan Qa5.
Import Qbg QQ Qab Qaa QasV.
Open Scope N_scope.
Local Opaque evaluate.
Import Q8K Qabj.
 
Section Walk.
Variables (K:list mlstring)(mark:prog 64->bool)(allow:funname->bool)(leaf cut:prog 64->bool)
(effect nested:funname->list(exp 64)->bool).
Definition free_name x:=negb(existsb(fun k=>bool_decide(k=x))K).
Fixpoint keeps(p:prog 64):bool:=if leaf p then true else match p with
|Skip|panLang.Return _|Raise _ _=>true
|Assign Local x _=>free_name x
|Seq a b|If _ a b=>keeps a &&keeps b
|While _ b=>ordinary_with_bytes b &&keeps b
|Dec x _ _ b=>free_name x &&keeps b
|DecCall x _ f args b=>effect f args &&free_name x &&keeps b
|Call(Some(None,None))f args=>effect f args
|Call(Some(Some(Local,x),None))f args=>effect f args &&free_name x
|_=>false end.
Fixpoint exits(p:prog 64):bool:=if cut p then true else match p with
|Skip|panLang.Return _|Raise _ _|Assign _ _ _|Store _ _|Call(Some(_,None))_ _=>true
|Seq a b=>exits a &&keeps a &&exits b
|If _ a b=>exits a &&exits b
|While _ b=>exits b &&ordinary_with_bytes b &&keeps b
|Dec x _ _ b=>free_name x &&exits b
|DecCall x _ f args b=>effect f args &&free_name x &&exits b
|_=>false end.
Fixpoint walk(p:prog 64):bool:=if excludes_site mark allow p then true else if cut p then true else negb(mark p) &&match p with
|Dec x _ _ b=>free_name x &&walk b
|Seq a b=>walk a &&walk b &&(excludes_site mark allow b ||keeps a)
|If _ a b=>walk a &&walk b
|While _ b=>walk b &&ordinary_with_bytes b &&keeps b
|DecCall x _ f args b=>(allow f ||nested f args) &&free_name x &&walk b &&(excludes_site mark allow b ||effect f args)
|Call(Some(_,None))f args=>allow f ||nested f args
|_=>false end.

Context {F:Type}(root:prog 64)(start:state 64 F)(L M:state 64 F->Prop)(Site:prog 64->state 64 F->Prop).
Hypothesis coded:code start=guest_table.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Hypothesis same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->L s ->L t.
Hypothesis exit:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->M s ->M t.
Hypothesis seed:forall s,L s ->M s.
Hypothesis leaves:forall p s t,leaf p=true ->reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Hypothesis effects:forall p u f args body ls rt v t,effect f args=true ->calls_here p f args ->
reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Hypothesis inner:forall p u f args body ls rt v z,nested f args=true ->calls_here p f args ->
reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
forall q t,reached body(set_locals ls(dec_clock u))q t ->mark q=true ->Site q t.

Hypothesis cut_exits:forall p s v t,cut p=true ->reached root start p s ->L s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->M t.
Hypothesis cut_sites:forall p s,cut p=true ->reached root start p s ->~stopped(fst(evaluate(p,s))) ->L s ->
forall q t,reached p s q t ->mark q=true ->Site q t.

Lemma effect_at p u f args body ls rt v t:reached root start p u ->effect f args=true ->calls_here p f args ->
L u ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Proof. intros A B C D E G;exact(effects p u f args body ls rt v t B C A D E G). Qed.
Lemma free_name_other x k:free_name x=true ->List.In k K ->k<>x.
Proof.
intros Free I ->;unfold free_name in Free;apply Bool.negb_true_iff in Free.
rewrite(proj2(List.existsb_exists _ _)(ex_intro _ x(conj I(proj2(bool_decide_spec _)eq_refl))))in Free;discriminate Free.
Qed.
Lemma set_var_keeps x v s:free_name x=true ->L s ->L(set_var x v s).
Proof.
intros Free;refine(same s(set_var x v s)eq_refl eq_refl eq_refl _);intros k I;cbn[set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(free_name_other x k Free I(eq_sym E))|reflexivity].
Qed.
Lemma restore_keeps x (s u:state 64 F) saved:free_name x=true ->L u ->L(set_locals(res_var(locals u)(x,saved))u).
Proof.
intros Free;refine(same u(set_locals(res_var(locals u)(x,saved))u)eq_refl eq_refl eq_refl _);intros k I;cbn[set_locals locals].
rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[E|_];[|reflexivity].
first[contradiction(free_name_other x k Free I E)|contradiction(free_name_other x k Free I(eq_sym E))].
Qed.

Lemma keeps_sound p:keeps p=true ->forall s t,reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Proof.
induction p;intros Check st fin At Init Run;cbn[keeps]in Check;
match type of Check with context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Leaf end;
try exact(leaves _ st fin Leaf At Init Run);try discriminate Check.
all:try solve[rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;exact Init].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(Free & Body).
destruct(eval st e)as[val|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
change(set_locals _ st)with(set_var m val st)in Run.
destruct(evaluate(p,_))as[res u]eqn:B;injection Run as -> <-.
apply(restore_keeps m st);[exact Free|].
refine(IHp Body _ u (reached_child _ _ _ _ _ _ At (dec_run _ _ _ _ _ _ Read (proj1(bool_decide_spec _)Shape))) (set_var_keeps m val st Free Init) B).
- destruct v;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e);[|discriminate Run];destruct(is_valid_value _ _ _ _);[|discriminate Run].
injection Run as <-;exact(set_var_keeps m _ st Check Init).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(A & B).
destruct(evaluate(p1,st))as[[res|]u]eqn:U;[discriminate Run|].
exact(IHp2 B u fin(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ U))
(IHp1 A st u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Init U)Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(A & B).
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Next;cbv beta in Next.
destruct(negb _);[exact(IHp1 A st fin Next Init Run)|exact(IHp2 B st fin Next Init Run)].
- apply andb_true_iff in Check as(Ord & Body).
remember(clock st)as fuel eqn:Fuel;revert st Fuel At Init Run.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st -> At Init Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;exact Init].
destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(p,dec_clock st))as[res u]eqn:B.
pose proof(byte_flow_sound p Ord _ _ _ B)as Flow.
destruct res as[res|];[destruct res;try discriminate Run;contradiction Flow|].
assert(Lu:L u)by exact(IHp Body _ u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick))
(same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)B).
pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl.
exact(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ At
(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))Lu Run).
- destruct o as[[[[[|]x]|][handler|]]|];try discriminate Check.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];
destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run];
destruct res;try discriminate Run;destruct(negb _);try discriminate Run.
+ apply andb_true_iff in Check as(Eff & Free).
destruct(is_valid_value _ _ _ _);[|discriminate Run];injection Run as <-.
cbn[set_kvar];apply(set_var_keeps x _ _ Free).
exact(effect_at _ st m l body ls rt v u At Eff(conj eq_refl eq_refl)Init(ex_intro _ vs(conj Args(conj Look Tick)))B).
+ injection Run as <-.
exact(effect_at _ st m l body ls rt v u At Check(conj eq_refl eq_refl)Init(ex_intro _ vs(conj Args(conj Look Tick)))B).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
repeat rewrite andb_true_iff in Check;destruct Check as((Eff & Free) & Body).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];
destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run].
destruct res;try discriminate Run;destruct(_ && _)%bool eqn:Shapes;[|discriminate Run].
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call st m0 l body ls rt)as Enter.
apply andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2.
destruct(evaluate(p,_))as[res w]eqn:C;injection Run as -> <-.
apply(restore_keeps m st);[exact Free|].
refine(IHp Body _ w (reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter B S1 S2))
(set_var_keeps m v _ Free(effect_at _ st m0 l body ls rt v u At Eff(conj eq_refl eq_refl)Init Enter B)) C).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;discriminate Run.
Qed.

Lemma exit_locals u l:M u ->M(set_locals l u).
Proof. exact(exit u(set_locals l u)eq_refl eq_refl eq_refl). Qed.
Lemma exits_sound p:exits p=true ->forall s t v,reached root start p s ->L s ->evaluate(p,s)=(Some(panSem.Return v),t) ->M t.
Proof.
induction p;intros Check st fin val At Init Run;cbn[exits]in Check;
match type of Check with context[if cut ?q then _ else _]=>destruct(cut q)eqn:Stop end;
try exact(cut_exits _ st val fin Stop At Init Run);try discriminate Check.
- rewrite evaluate_eqn in Run;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(Free & Body).
destruct(eval st e)as[w|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
change(set_locals _ st)with(set_var m w st)in Run.
destruct(evaluate(p,_))as[res u]eqn:B;injection Run as -> <-.
apply exit_locals;refine((IHp Body _ u val(reached_child _ _ _ _ _ _ At (dec_run _ _ _ _ _ _ Read (proj1(bool_decide_spec _)Shape))) (set_var_keeps m w st Free Init) B)).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e);[|discriminate Run];destruct(is_valid_value _ _ _ _);discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|],(eval st e0);try discriminate Run;destruct(mem_stores _ _ _ _);discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
repeat rewrite andb_true_iff in Check;destruct Check as((A & Ka) & B).
destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+ injection Run as -> ->;exact(IHp1 A st fin val(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Init U).
+ exact(IHp2 B u fin val(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ U))
(keeps_sound p1 Ka st u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Init U)Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(A & B).
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Next;cbv beta in Next.
destruct(negb _);[exact(IHp1 A st fin val Next Init Run)|exact(IHp2 B st fin val Next Init Run)].
- repeat rewrite andb_true_iff in Check;destruct Check as((Ex & Ord) & Body).
remember(clock st)as fuel eqn:Fuel;revert st Fuel At Init Run.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st -> At Init Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|discriminate Run].
destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(p,dec_clock st))as[res u]eqn:B.
pose proof(byte_flow_sound p Ord _ _ _ B)as Flow.
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick))as Inside.
pose proof(same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)as Here.
destruct res as[res|].
{ destruct res;try discriminate Run;contradiction Flow. }
pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl.
exact(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ At
(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))(keeps_sound p Body _ u Inside Here B)Run).
- destruct o as[[dst[handler|]]|];try discriminate Check.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate Run];
destruct(lookup_code _ _ _)as[[body[ls rt]]|];[|discriminate Run];
destruct(clock st=?0);[discriminate Run|];
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u];destruct res as[res|];[|discriminate Run];
destruct res;try discriminate Run;destruct(negb _);try discriminate Run.
destruct dst as[[kind x]|];[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
repeat rewrite andb_true_iff in Check;destruct Check as((Eff & Free) & Body).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];
destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run].
destruct res;try discriminate Run;destruct(_ && _)%bool eqn:Shapes;[|discriminate Run].
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call st m0 l body ls rt)as Enter.
apply andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2.
destruct(evaluate(p,_))as[res w]eqn:C;injection Run as -> <-.
apply exit_locals;refine((IHp Body _ w val(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter B S1 S2))
(set_var_keeps m v _ Free(effect_at _ st m0 l body ls rt v u At Eff(conj eq_refl eq_refl)Init Enter B)) C)).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(FLOOKUP _ _),(eval st e);try discriminate Run;destruct(_ && _)%bool;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e);[|discriminate Run];destruct(_<=?_);[|discriminate Run];injection Run as _ <-.
exact(exit st(empty_locals st)eq_refl eq_refl eq_refl(seed st Init)).
Qed.

Lemma called_returns p(u:state 64 F) f args body ls rt:handler_mark p=false ->~stopped(fst(evaluate(p,u))) ->
calls_here p f args ->QJ.entry_call u f args body ls rt ->
exists v z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z).
Proof.
intros Plain Good Here Enter.
assert(Edge:child_run p u body(set_locals ls(dec_clock u))).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Calm:~stopped(fst(evaluate(body,set_locals ls(dec_clock u)))))by(intro B;exact(Good(child_stopped _ _ _ _ Plain Edge B))).
assert(Alive:~broken(fst(evaluate(p,u)))).
{ intro B;apply Good;destruct B as[->| ->];exact Logic.I. }
destruct(called_body_finishes p u p u f args body ls rt Alive (reached_root _ _) Here Enter)as(r & t & Run & Kind).
rewrite Run in Calm|-*;destruct Kind as[(v & ->)|[(tag & v & ->)|(e & ->)]];
[exists v,t;reflexivity|exfalso;exact(Calm Logic.I)|exfalso;exact(Calm Logic.I)].
Qed.

Theorem walk_sound p:walk p=true ->forall s q t,reached root start p s ->~stopped(fst(evaluate(p,s))) ->L s ->
reached p s q t ->mark q=true ->Site q t.
Proof.
assert(Next:forall p(s:state 64 F) x u,~stopped(fst(evaluate(p,s))) ->handler_mark p=false ->child_run p s x u ->~stopped(fst(evaluate(x,u)))).
{ intros p0 s0 x u Good Plain Edge B;exact(Good(child_stopped _ _ _ _ Plain Edge B)). }
induction p;intros Check st site fin Root Good Init At Mark;cbn[walk]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach mark allow closed _ _ _ _ (path_code _ _ coded _ _ Root) Safe At);congruence];
match type of Check with context[if cut ?q then _ else _]=>destruct(cut q)eqn:Stop end;
try exact(cut_sites _ st Stop Root Good Init site fin At Mark);
apply andb_true_iff in Check as(Off & Check);apply Bool.negb_true_iff in Off;try discriminate Check;
destruct(reach_first _ _ _ _ At)as[(<- & _)|(x & u & Edge & Tail)];try congruence;
pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path;pose proof(path_code _ _ coded _ _ Root)as Cs;
repeat rewrite andb_true_iff in Check.
- pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
inversion Edge;subst;destruct Check as(Free & Body).
exact(IHp Body _ _ _ Path Live(set_var_keeps m val st Free Init)Tail Mark).
- pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
destruct Check as((A & B) & Prefix);inversion Edge;subst.
+ exact(IHp1 A _ _ _ Path Live Init Tail Mark).
+ apply orb_true_iff in Prefix as[Bad|Keep].
{ pose proof(excluded_reach mark allow closed _ _ _ _ (path_code _ _ coded _ _ Path) Bad Tail);congruence. }
exact(IHp2 B _ _ _ Path Live(keeps_sound p1 Keep _ _(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ _))Init ltac:(eassumption))Tail Mark).
- pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
destruct Check as(A & B);inversion Edge;subst.
match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;
[exact(IHp1 A _ _ _ Path Live Init Tail Mark)|exact(IHp2 B _ _ _ Path Live Init Tail Mark)].
- destruct Check as((Body & Ord) & Keep).
clear x u Edge Tail Path Cs.
remember(clock st)as fuel eqn:Fuel;revert st Fuel Root Good Init At.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st -> Root Good Init At.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(x & u & Edge & Tail)];try congruence.
pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path.
pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
pose proof(same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)as Here.
inversion Edge;subst.
+ exact(IHp Body _ _ _ Path Live Here Tail Mark).
+ match goal with B:evaluate(p,dec_clock st)=(?r,u),R:_ \/_ |- _=>
pose proof(byte_flow_sound p Ord _ _ _ B)as Flow;
pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl;
destruct R as[->| ->];[|contradiction Flow];
refine(IH(clock u)ltac:(lia)u eq_refl Path Live(keeps_sound p Keep _ u _ Here B)Tail);
eapply reached_child;[exact Root|eapply while_body_run;eassumption] end.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
apply orb_true_iff in Check as[Out|In];
[pose proof(excluded_body mark allow closed _ _ _ _ _ _ Cs E Out)as Bad;
pose proof(excluded_reach mark allow closed _ _ _ _ (path_code _ _ coded _ _ Path) Bad Tail);congruence
|destruct(called_returns _ st _ _ _ _ _ (eq_refl:handler_mark(Call(Some(dst,None))m l)=false) Good (conj eq_refl eq_refl) E)as(v & z & Run);
exact(inner(Call(Some(dst,None))m l) st _ _ _ _ _ v z In (conj eq_refl eq_refl) Root Init E Run site fin Tail Mark)] end.
- destruct Check as(((Allowed & Free) & Rest) & Effect);inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
apply orb_true_iff in Allowed as[Out|In];
[pose proof(excluded_body mark allow closed _ _ _ _ _ _ Cs E Out)as Bad;
pose proof(excluded_reach mark allow closed _ _ _ _ (path_code _ _ coded _ _ Path) Bad Tail);congruence
|destruct(called_returns(DecCall m s m0 l p) st _ _ _ _ _ eq_refl Good (conj eq_refl eq_refl) E)as(v & z & Run);
exact(inner(DecCall m s m0 l p) st _ _ _ _ _ v z In (conj eq_refl eq_refl) Root Init E Run site fin Tail Mark)] end.
+ pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
apply orb_true_iff in Effect as[Bad|Eff].
{ pose proof(excluded_reach mark allow closed _ _ _ _ (path_code _ _ coded _ _ Path) Bad Tail);congruence. }
match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return ?w),?z) |- _=>
refine(IHp Rest _ _ _ Path Live(set_var_keeps m w _ Free(effect_at _ st m0 l _ _ _ w z Root Eff _ Init E B))Tail Mark);
split;reflexivity end.
Qed.
End Walk.
End Qaac.

Module Qab0.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac.
Import Qg4 Qdb Qay Qbc Qbp Qdq Qa1S.

Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation jdel:=(function_body guestFn_jdel).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation deleter:=(function_body guestFn_htab_del).
 
Definition query_header (p:prog 64):bool:=match p with
|Seq(panLang.Call _ f _)(DecCall _ _ g [panLang.Load One(Op asm.Add[Var Global h;_]);_] _)=>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(h=strlit "ts")
|_=>false end.
Definition site_mark p:=setter_header p ||deleter_header p ||query_header p.
Definition plain_names:=Eval vm_compute in quiet_names site_mark 200 tail_names.
Definition plain f:=existsb(fun k=>bool_decide(k=f))plain_names.
Definition below_header(p:prog 64):prog 64:=match p with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example site_mark_checks:
forallb(excluded_entry site_mark plain)(functions guestAst)=true /\
site_mark setter=true /\site_mark deleter=true /\site_mark query=true /\
excludes_site site_mark plain(below_header setter)=true /\excludes_site site_mark plain(below_header deleter)=true /\
query_header setter=false /\query_header deleter=false /\deleter_header setter=false /\setter_header deleter=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma entry_shape {F}(u:state 64 F) f args body ls rt ps b0 rt0:code u=guest_table ->
QJ.entry_call u f args body ls rt ->FLOOKUP guest_table f=Some(ps,(b0,rt0)) ->
body=b0 /\exists vs,extra.OPT_MMAP(eval u)args=Some vs /\ls=FUPDATE_LIST FEMPTY(Galette.HOL.src.list.src.list.ZIP(List.map fst ps,vs)).
Proof.
intros C (vs & Args & Look & _) Fn;unfold lookup_code in Look;rewrite C,Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- _.
split;[reflexivity|exists vs;exact(conj Args eq_refl)].
Qed.

 
Lemma leaf_routine {F}(en:state 64 F) p q t:code en=guest_table ->p=setter \/p=deleter ->
reached p en q t ->site_mark q=true ->q=p /\t=en.
Proof.
intros C Kind At Mark;destruct site_mark_checks as(Closed & _ & _ & _ & Below1 & Below2 & _).
destruct(reach_first _ _ _ _ At)as[(-> & ->)|(x & u & Edge & Tail)];[auto|exfalso].
assert(Off:excludes_site site_mark plain x=true)by(destruct Kind as[->| ->];inversion Edge;subst;assumption).
pose proof(excluded_reach site_mark plain Closed _ _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _)Edge))Off Tail).
congruence.
Qed.

Section Bodies.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.

Definition good (q:prog 64)(t:S):Prop:=
(q=query ->Pk t /\exists key,Key t key /\has_word t(strlit "addr")key) /\
(q=setter ->Pk t /\set_operands bs tx msg t) /\(q=deleter ->Pk t /\delete_operands tx t).
Definition rule (body:prog 64)(en:S):Prop:=forall v z,evaluate(body,en)=(Some(panSem.Return v),z) ->
(forall q t,reached body en q t ->site_mark q=true ->good q t) /\Pk z /\keep en z.

Lemma good_setter (t:S):Pk t ->set_operands bs tx msg t ->good setter t.
Proof.
intros P Q;destruct site_mark_checks as(_ & Ms & Md & Mq & _ & _ & N1 & N2 & N3 & N4).
split;[intro E;apply(f_equal query_header)in E;rewrite N1 in E;vm_compute in E;discriminate E|].
split;[intros _;exact(conj P Q)|intro E;apply(f_equal deleter_header)in E;rewrite N3 in E;vm_compute in E;discriminate E].
Qed.
Lemma good_deleter (t:S):Pk t ->delete_operands tx t ->good deleter t.
Proof.
intros P Q;destruct site_mark_checks as(_ & Ms & Md & Mq & _ & _ & N1 & N2 & N3 & N4).
split;[intro E;apply(f_equal query_header)in E;rewrite N2 in E;vm_compute in E;discriminate E|].
split;[intro E;apply(f_equal setter_header)in E;rewrite N4 in E;vm_compute in E;discriminate E|intros _;exact(conj P Q)].
Qed.
Lemma good_query (t:S) key:Pk t ->Key t key ->has_word t(strlit "addr")key ->good query t.
Proof.
intros P K A.
split;[intros _;exact(conj P(ex_intro _ key(conj K A)))|].
split;intro E;[apply(f_equal setter_header)in E|apply(f_equal deleter_header)in E];vm_compute in E;discriminate E.
Qed.

Lemma keep_refl (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->keep s t.
Proof. exact(history_relocation_data log s t bs tx msg fence first). Qed.
Lemma keep_trans (s u t:S):keep s u ->keep u t ->keep s t.
Proof. exact(history_relocation_trans log s u t bs tx msg fence first). Qed.

Theorem setter_sites (en:S):code en=guest_table ->Pk en ->set_operands bs tx msg en ->
forall q t,reached setter en q t ->site_mark q=true ->good q t.
Proof. intros C P Q q t At Mark;destruct(leaf_routine en setter q t C (or_introl eq_refl) At Mark)as(-> & ->);exact(good_setter en P Q). Qed.



 
Definition table_call name (f:funname)(args:list(exp 64)):=bool_decide(f=name).
Example journal_walks:
walk [] site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(table_call(strlit "htab_set"))jset=true /\
walk [] site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(table_call(strlit "htab_del"))jdel=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma journal_sites (en:S) body name target ps rt0:mapped en ->
walk [] site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(table_call name)body=true ->
FLOOKUP guest_table name=Some(ps,(target,rt0)) ->target=setter \/target=deleter ->
(exists v z,evaluate(body,en)=(Some(panSem.Return v),z)) ->
forall q t,reached body en q t ->site_mark q=true ->q=target /\reached body en target t.
Proof.
intros M Walk Fn Kind (v & z & Run) q t At Mark.
refine(walk_sound [] site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(table_call name)body en(fun _=>True)
(fun q t=>q=target /\reached body en target t)(proj1 M)(proj1 site_mark_checks)(fun _ _ _ _ _ _ _=>Logic.I)
(fun _ _ _ _ _ _ _=>Logic.I)ltac:(intros;exact Logic.I) _ _
body Walk en q t(reached_root _ _)(return_unstopped _ _ _ _ Run)Logic.I At Mark).
- intros p u f args b ls rt w y Name Here Visit _ Enter _ q0 t0 Inside Mark0.
apply bool_decide_spec in Name;subst f.
destruct(entry_shape u name args b ls rt ps target rt0(path_code _ _ (proj1 M) _ _ Visit)Enter Fn)as(-> & _).
assert(Edge:reached body en target(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact Visit|].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(leaf_routine _ target q0 t0 (path_code _ _ (proj1 M) _ _ Edge) Kind Inside Mark0)as(-> & ->).
exact(conj eq_refl Edge).
- intros;discriminate.
Qed.

Theorem jset_rule (en:S) key value:mapped en ->Pk en ->Key en key ->
(exists tab,gas_cell en tx 16=Word tab /\has_word en(strlit "t")tab) ->
has_word en(strlit "key")key ->has_word en(strlit "value")value ->rule jset en.
Proof.
intros M P K (tab & Field & T) Ky V v z Run.
split;[|exact(packet_jset O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z key value v M P K
(ex_intro _ tab(conj Field T))Ky V Run)].
intros q t At Mark.
destruct(journal_sites en jset(strlit "htab_set")setter _ _ M (proj1 journal_walks)
(ltac:(vm_compute;reflexivity):FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))
(or_introl eq_refl)(ex_intro _ v(ex_intro _ z Run))q t At Mark)as(-> & Seen).
destruct(jset_setter_state O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z t tab key value v M P T Ky V Run Seen)
as(Pt & Pass & Cells & Tt & Kt & Vt).
apply(good_setter t Pt).
refine(account_set_operands O ws item bs pl rows n bo arr tx log buf msg fence first t key value tab Pt
(packet_key_keep bs tx log msg fence first en t key Pass K) _ Tt Kt Vt).
rewrite Cells by lia;exact Field.
Qed.

Theorem jdel_sites (en z:S) key tab v:mapped en ->Pk en ->gas_cell en tx 32=Word tab ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
evaluate(jdel,en)=(Some(panSem.Return v),z) ->
forall q t,reached jdel en q t ->site_mark q=true ->good q t.
Proof.
intros M P Field T Ky Run q t At Mark.
destruct(journal_sites en jdel(strlit "htab_del")deleter _ _ M (proj2 journal_walks)
(ltac:(vm_compute;reflexivity):FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(deleter,One)))
(or_intror eq_refl)(ex_intro _ v(ex_intro _ z Run))q t At Mark)as(-> & Seen).
destruct(jdel_deleter_state O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z t tab key v M P T Ky Run Seen)
as(Pt & _ & Cells & Tt).
apply(good_deleter t Pt);exists tab;split;[rewrite Cells by lia;exact Field|exact Tt].
Qed.

 
Local Abbreviation addr_name:=[strlit "addr"].
Section Rule.
Variables (en:S)(key:word 64)(body:prog 64)(leaf cut:prog 64->bool)(nested:funname->list(exp 64)->bool)(fresh:funname->bool).
Definition inv (s:S):=Pk s /\keep en s /\has_word s(strlit "addr")key.
Definition calm_effect f args:=nested f args ||arithmetic_reader 10 f ||fresh f.


Theorem body_rule:mapped en ->Pk en ->has_word en(strlit "addr")key ->
walk addr_name site_mark plain leaf cut calm_effect nested body=true ->
exits addr_name leaf cut calm_effect body=true ->
(forall p s t,leaf p=true ->reached body en p s ->inv s ->evaluate(p,s)=(None,t) ->inv t) ->
(forall p u f args b ls rt v t,fresh f=true ->calls_here p f args ->reached body en p u ->inv u ->
QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->Pk t /\keep u t) ->
(forall p u f args b ls rt,nested f args=true ->calls_here p f args ->reached body en p u ->inv u ->
QJ.entry_call u f args b ls rt ->rule b(set_locals ls(dec_clock u))) ->
(forall p s v t,cut p=true ->reached body en p s ->inv s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Pk t /\keep s t) ->
(forall p s,cut p=true ->reached body en p s ->~stopped(fst(evaluate(p,s))) ->inv s ->
forall q t,reached p s q t ->site_mark q=true ->good q t) ->
rule body en.
Proof.
intros M P A Walk Exits Leaves Fresh Nested CutExit CutSite v z Run.
assert(Same:forall s t:S,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k addr_name ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->inv s ->inv t).
{ intros s t D Dm B Loc (Ps & Ks & As).
split;[exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first s t D Dm B Ps)|].
split;[exact(keep_trans en s t Ks(keep_refl s t D Dm B))|unfold has_word;rewrite Loc by(left;reflexivity);exact As]. }
assert(Exit:forall s t:S,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Pk s /\keep en s ->Pk t /\keep en t).
{ intros s t D Dm B (Ps & Ks).
split;[exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first s t D Dm B Ps)|exact(keep_trans en s t Ks(keep_refl s t D Dm B))]. }
assert(Back:forall (u t:S),inv u ->Pk t ->keep u t ->inv(set_locals(locals u)t)).
{ intros u t (Pu & Ku & Au) Pt Kt.
split;[exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first t(set_locals(locals u)t)eq_refl eq_refl eq_refl Pt)|].
split;[exact(keep_trans en t(set_locals(locals u)t)(keep_trans en u t Ku Kt)(keep_refl t(set_locals(locals u)t)eq_refl eq_refl eq_refl))|exact Au]. }
assert(Effects:forall p u f args b ls rt w t,calm_effect f args=true ->calls_here p f args ->
reached body en p u ->inv u ->QJ.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return w),t) ->inv(set_locals(locals u)t)).
{ intros p u f args b ls rt w t Eff Here At Iu Enter Ev.
unfold calm_effect in Eff;repeat rewrite orb_true_iff in Eff;destruct Eff as[[N|R]|F0].
- destruct(Nested p u f args b ls rt N Here At Iu Enter w t Ev)as(_ & Pt & Kt).
exact(Back u t Iu Pt(keep_trans u(set_locals ls(dec_clock u))t(keep_refl u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl)Kt)).
- pose proof Enter as(vs & _ & Look & _);pose proof(path_code _ _ (proj1 M) _ _ At)as Cu.
pose proof(arithmetic_reader_sound 10 f R vs b ls rt ltac:(rewrite <-Cu;exact Look) _ _ _ (Cu:code(set_locals ls(dec_clock u))=guest_table)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & B & _).
refine(Same u(set_locals(locals u)t)D Dm B(fun _ _=>eq_refl)Iu).
- destruct(Fresh p u f args b ls rt w t F0 Here At Iu Enter Ev)as(Pt & Kt);exact(Back u t Iu Pt Kt). }
assert(Init:inv en)by exact(conj P(conj(keep_refl en en eq_refl eq_refl eq_refl)A)).
split.
- intros q0 t0;refine(walk_sound addr_name site_mark plain leaf cut calm_effect nested body en inv good(proj1 M)(proj1 site_mark_checks)
Same Leaves Effects _ CutSite body Walk en q0 t0(reached_root _ _)(return_unstopped _ _ _ _ Run)Init).
intros p u f args b ls rt w y N Here At Iu Enter Ev.
exact(proj1(Nested p u f args b ls rt N Here At Iu Enter w y Ev)).
- refine(exits_sound addr_name leaf cut calm_effect body en inv(fun s=>Pk s /\keep en s)Same Exit(fun s I=>conj(proj1 I)(proj1(proj2 I)))
Leaves Effects _ body Exits en z v(reached_root _ _)Init Run).
intros p s w t C At Is Ev;destruct(CutExit p s w t C At Is Ev)as(Pt & Kt).
exact(conj Pt(keep_trans en s t(proj1(proj2 Is))Kt)).
Qed.
End Rule.
End Bodies.
End Qab0.

Module Qab1.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qcr.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0.
Import Qg4 Qdb Qay Qbc Qbp Qdq Qa1S Qn5.
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation set_account:=(function_body guestFn_set_account).
Local Abbreviation destroy_account:=(function_body guestFn_destroy_account).


Ltac entry_values C Enter Fn :=
let vs:=fresh "vs" in let Args:=fresh "Args" in let Look:=fresh "Look" in let T:=fresh "Shapes" in
destruct Enter as(vs & Args & Look & _);unfold lookup_code in Look;rewrite C,Fn in Look;
destruct(_ && _)%bool eqn:T in Look;[|discriminate Look];injection Look as <- <- _;
apply andb_true_iff in T as(_ & T);apply bool_decide_spec in T;
split;[reflexivity|];cbn[extra.OPT_MMAP]in Args;
repeat match type of Args with context[eval ?u ?e]=>destruct(eval u e)eqn:?;[|discriminate Args] end;cbn in Args;
injection Args as <-;
repeat match goal with H:Galette.HOL.src.list.src.list.LIST_REL _ (_::_) (_::_) |- _=>inversion H;subst;clear H end;
repeat match goal with H:?P |- _=>let Q:=eval cbn in P in lazymatch Q with One=shape_of ?v=>
let N:=fresh in pose proof(eq_sym(H:One=shape_of v))as N;clear H;destruct(shape_one v N)as([?w] & ->);clear N end end.
Lemma one_param {F}(u:state 64 F) f e b ls rt x b0 rt0:code u=guest_table ->
FLOOKUP guest_table f=Some([(x,One)],(b0,rt0)) ->QJ.entry_call u f [e] b ls rt ->
b=b0 /\exists w,eval u e=Some(ValWord w) /\ls=FEMPTY|+(x,ValWord w).
Proof. intros C Fn Enter;entry_values C Enter Fn;eexists;repeat split;reflexivity. Qed.
Lemma two_params {F}(u:state 64 F) f e1 e2 b ls rt x y b0 rt0:code u=guest_table ->
FLOOKUP guest_table f=Some([(x,One);(y,One)],(b0,rt0)) ->QJ.entry_call u f [e1;e2] b ls rt ->
b=b0 /\exists w1 w2,eval u e1=Some(ValWord w1) /\eval u e2=Some(ValWord w2) /\ls=FEMPTY|+(x,ValWord w1)|+(y,ValWord w2).
Proof. intros C Fn Enter;entry_values C Enter Fn;do 2 eexists;repeat split;reflexivity. Qed.
Lemma three_params {F}(u:state 64 F) f e1 e2 e3 b ls rt x y z b0 rt0:code u=guest_table ->
FLOOKUP guest_table f=Some([(x,One);(y,One);(z,One)],(b0,rt0)) ->QJ.entry_call u f [e1;e2;e3] b ls rt ->
b=b0 /\exists w1 w2 w3,eval u e1=Some(ValWord w1) /\eval u e2=Some(ValWord w2) /\eval u e3=Some(ValWord w3) /\
ls=FEMPTY|+(x,ValWord w1)|+(y,ValWord w2)|+(z,ValWord w3).
Proof. intros C Fn Enter;entry_values C Enter Fn;do 3 eexists;repeat split;reflexivity. Qed.

Example account_decls:
FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_account,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)) /\
FLOOKUP guest_table(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_account,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition addr_first (args:list(exp 64)):=match args with Var Local k::_=>bool_decide(k=strlit "addr")|_=>false end.
Definition no_prog(p:prog 64):=false.
Definition no_name(f:funname):=false.
Definition set_call (f:funname)(args:list(exp 64)):=bool_decide(f=strlit "jset") &&match args with
[panLang.Load One(Op asm.Add[Var Global g;panLang.Const off]);Var Local k;Var Local v]=>
bool_decide(g=strlit "ts")&&bool_decide(off=n2w 16)&&bool_decide(k=strlit "addr")&&bool_decide(v=strlit "a")
|_=>false end.
Definition destroy_call (f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_storage")&&addr_first args&&Nat.eqb(List.length args)1
||bool_decide(f=strlit "set_account")&&addr_first args&&Nat.eqb(List.length args)2.
Definition commit_call (f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_account")&&addr_first args&&Nat.eqb(List.length args)1
||bool_decide(f=strlit "set_account")&&addr_first args&&Nat.eqb(List.length args)2.
Example account_walks:
let ok:=fun nested p=>walk[strlit "addr"]site_mark plain no_prog no_prog(calm_effect nested no_name)nested p&&
exits[strlit "addr"]no_prog no_prog(calm_effect nested no_name)p in
ok set_call set_account=true /\ok destroy_call destroy_account=true /\ok commit_call commit=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma addr_entry {F}(u:state 64 F) f args b ls rt b0 key (ps:list(mlstring*shape)):code u=guest_table ->
FLOOKUP guest_table f=Some(ps,(b0,One)) ->
(ps=[(strlit "addr",One)] /\List.length args=1%nat \/exists y,ps=[(strlit "addr",One);(y,One)] /\y<>strlit "addr" /\List.length args=2%nat) ->
addr_first args=true ->has_word u(strlit "addr")key ->QJ.entry_call u f args b ls rt ->
b=b0 /\has_word(set_locals ls(dec_clock u))(strlit "addr")key /\
forall y e,ps=[(strlit "addr",One);(y,One)] ->y<>strlit "addr" ->args=[Var Local(strlit "addr");e] ->
exists w,eval u e=Some(ValWord w) /\has_word(set_locals ls(dec_clock u))y w.
Proof.
intros C Fn Shape First A Enter.
destruct args as[|e args];[discriminate First|].
destruct e;try discriminate First;destruct v;try discriminate First.
cbn[addr_first]in First;apply bool_decide_spec in First;subst m.
destruct Shape as[(-> & Len)|(y & -> & Ny & Len)].
- destruct args as[|e2 args];[|discriminate Len].
destruct(one_param u f _ b ls rt _ _ _ C Fn Enter)as(-> & w & Ev & ->).
change(FLOOKUP(locals u)(strlit "addr")=Some(ValWord w))in Ev;unfold has_word in A;rewrite A in Ev;injection Ev as <-.
split;[reflexivity|split;[|intros;discriminate]].
unfold has_word;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct args as[|e2[|e3 args]];try discriminate Len.
destruct(two_params u f _ e2 b ls rt _ _ _ _ C Fn Enter)as(-> & w & w2 & Ev & Ev2 & ->).
change(FLOOKUP(locals u)(strlit "addr")=Some(ValWord w))in Ev;unfold has_word in A;rewrite A in Ev;injection Ev as <-.
split;[reflexivity|split].
+ unfold has_word;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
+ intros y0 e E _ E2;injection E as <-;injection E2 as <-;exists w2;split;[exact Ev2|].
unfold has_word;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.

Section Accounts.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.

Lemma inv_key en key (s:S):Key en key ->inv O ws item bs pl rows n bo arr tx log buf msg fence first en key s ->Key s key.
Proof. intros K(_ & Pass & _);exact(packet_key_keep bs tx log msg fence first en s key Pass K). Qed.
Lemma entry_packet (u:S) ls:Pk u ->Pk(set_locals ls(dec_clock u)).
Proof. exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl). Qed.
Lemma entry_key (u:S) ls key:Key u key ->Key(set_locals ls(dec_clock u))key.
Proof. exact(packet_key_keep bs tx log msg fence first u(set_locals ls(dec_clock u))key(keep_refl bs tx log msg fence first u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl)). Qed.
Lemma entry_mapped (u:S) ls:mapped u ->mapped(set_locals ls(dec_clock u)).
Proof. exact(fun M=>M). Qed.

Theorem set_account_rule (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->Rule set_account en.
Proof.
intros M P K A.
refine(body_rule O ws item bs pl rows n bo arr tx log buf msg fence first en key set_account no_prog no_prog set_call no_name M P A
(proj1(andb_prop _ _(proj1 account_walks)))(proj2(andb_prop _ _(proj1 account_walks)))
ltac:(intros;discriminate)ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold set_call in Name;apply andb_true_iff in Name as(F0 & Args);apply bool_decide_spec in F0;subst f.
repeat match type of Args with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate Args end.
repeat rewrite andb_true_iff in Args;destruct Args as(((G & Off) & Ka) & Va);apply bool_decide_spec in G,Off,Ka,Va;subst.
destruct(three_params u _ _ _ _ b ls rt _ _ _ _ _ (proj1 Mu)(proj1 account_decls)Enter)as(-> & t & k & a & Et & Ek & Ea & ->).
pose proof(proj1 Iu)as Pu.
destruct(packet_pointers O ws item bs pl rows n bo arr tx log buf msg fence first u Pu)as(_ & Ts).
destruct(table_field_loaded u(strlit "ts")16 _ Et)as(h & tab & Gh & _ & Cell & Eq).
rewrite Ts in Gh;injection Gh as <-;injection Eq as ->.
pose proof(proj2(proj2 Iu))as Au;change(FLOOKUP(locals u)(strlit "addr")=Some(ValWord k))in Ek.
unfold has_word in Au;rewrite Au in Ek;injection Ek as <-.
refine(jset_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key a(entry_mapped u _ Mu)(entry_packet u _ Pu)
(entry_key u _ key(inv_key en key u K Iu))(ex_intro _ tab(conj Cell _))_ _).
all:unfold has_word;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Accounts.
End Qab1.

Module QacD.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qqa Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1.
Import Qg4 Qdb Qay Qbc Qbp Qdq Qa1S QX0 Qanh QMw QcoB QbdK.
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation jdel:=(function_body guestFn_jdel).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation sk_make:=(function_body guestFn_sk_make).
Local Abbreviation set_account:=(function_body guestFn_set_account).
Local Abbreviation destroy_account:=(function_body guestFn_destroy_account).
Definition storage_call (f:funname)(args:list(exp 64)):=bool_decide(f=strlit "htab_set")||bool_decide(f=strlit "jdel").
Definition storage_effect (f:funname)(args:list(exp 64)):=
if bool_decide(f=strlit "htab_set")then true else if bool_decide(f=strlit "sk_make")then true else arithmetic_reader 10 f.
Example storage_walk:walk[]site_mark plain no_prog no_prog storage_effect storage_call clear_storage=true /\
forallb(fun k=>keeps_key k after_init_name setter &&keeps_key k after_init_name sk_make)name_keys=true.
Proof. vm_compute;split;reflexivity. Qed.
Example storage_decls:
FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(jdel,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Section Destroy.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Definition same_names (en:S) low (s:S):=
(forall k,List.In k name_keys ->FLOOKUP(globals s)k=FLOOKUP(globals en)k) /\allocated_through low(globals s).

Lemma storage_site_packet (en u:S) site f args hp:
mapped en ->Pk en ->heap_ptr_at en hp ->same_names en(w2n hp)u ->
reached clear_storage en site u ->calls_here site f args ->storage_clear_summarized_call f=true ->
Pk u /\(forall off,off+8<=72 ->gas_cell u tx off=gas_cell en tx off).
Proof.
intros M P Hp (Names & (top & Top & Grow & _)) At Here Kind.
pose proof P as((RM & Ix & Fl & Lk) & Own & (J & Cap & Sk) & _).
pose proof Layout as(Order & _ & Before & After & _).
destruct(indexed_storage_clear_reached_call_with_early en u site f args bs pl rows n bo arr tx log builder msg fence first
M RM Ix Fl Order Sk Lk At Here Kind)as(RM' & Ix' & Fl' & Lk' & Cells & _ & Early).
destruct(history_clear_prefix_effects en u site f args bs pl rows n bo arr tx log builder msg fence first
M RM Ix Fl Order Sk Lk At Here Kind)as(_ & Step).
split;[|exact Cells].
refine(packet_advance O ws item bs pl rows n bo arr tx log buf msg fence first Layout en u P
(conj RM'(conj Ix'(conj Fl' Lk'))) (proj1(Step O Own)) Names _ (reached_byte_order _ _ _ _ At) _ _
(history_words O ws item bs pl rows n bo arr tx log buf msg fence first Layout en u P Step)).
- rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity.
- intros q Hq;unfold heap_ptr_at in Hq,Hp;rewrite Hp in Hq;injection Hq as <-;exists top;exact(conj Top Grow).
- intros a L U;exact(Early a(conj L U)).
Qed.

Theorem destroy_storage_rule (en:S):mapped en ->Pk en ->Rule clear_storage en.
Proof.
intros M P v z Run.
split;[|exact(packet_destroy O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z v M P Run)].
pose proof P as(_ & _ & (_ & _ & Sk) & (hp & Hp & _ & Lim & _) & _).
pose proof Layout as((Lo & Hi) & _).
destruct(packet_pointers O ws item bs pl rows n bo arr tx log buf msg fence first en P)as(_ & Ts).
intros q t;refine(walk_sound[]site_mark plain no_prog no_prog storage_effect storage_call clear_storage en(same_names en(w2n hp))
(good O ws item bs pl rows n bo arr tx log buf msg fence first)(proj1 M)(proj1 site_mark_checks)
_ _ _ _ _ clear_storage(proj1 storage_walk)en q t(reached_root _ _)(return_unstopped _ _ _ _ Run)_).
- intros s u D _ _ _ (Names & Heap);pose proof(f_equal snd D:globals u=globals s)as G.
split;rewrite G;[exact Names|exact Heap].
- intros;discriminate.
- intros p u f args b ls rt w y Eff Here At (Names & Heap) Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Body:memory_globals y=memory_globals u \/((b=setter \/b=sk_make) /\evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return w),y))).
{ unfold storage_effect in Eff.
assert(Cases:arithmetic_reader 10 f=true \/f=strlit "htab_set" \/f=strlit "sk_make").
{ destruct(bool_decide(f=strlit "htab_set"))eqn:F1;[apply bool_decide_spec in F1;auto|];destruct(bool_decide(f=strlit "sk_make"))eqn:F2;[apply bool_decide_spec in F2;auto|left;exact Eff]. }
destruct Cases as[R|[->| ->]].
- left;pose proof Enter as(vs & _ & Look & _).
exact(arithmetic_reader_sound 10 f R vs b ls rt ltac:(rewrite <-(proj1 Mu);exact Look) _ _ _ (proj1 Mu:code(set_locals ls(dec_clock u))=guest_table)Ev).
- right;split;[left;exact(proj1(entry_shape u _ args b ls rt _ _ _(proj1 Mu)Enter(proj1 storage_decls)))|exact Ev].
- right;split;[right;exact(proj1(entry_shape u _ args b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2 storage_decls))))|exact Ev]. }
change(same_names en(w2n hp)y).
destruct Body as[D|(Kind & Ev')].
+ pose proof(f_equal snd D:globals y=globals u)as G;split;rewrite G;[exact Names|exact Heap].
+ pose proof(proj2 storage_walk)as All;rewrite List.forallb_forall in All.
split.
* intros k I;rewrite <-(Names k I);pose proof(All k I)as A;apply andb_true_iff in A as(A1 & A2).
refine(name_key_run b(set_locals ls(dec_clock u))y _ k I _(proj1 Mu)Ev').
destruct Kind as[->| ->];assumption.
* destruct Kind as[->| ->];[exact(returning_marked_heap_floor setter(set_locals ls(dec_clock u))y(w2n hp)w(proj1 Mu)eq_refl eq_refl eq_refl Heap Ev')|exact(returning_marked_heap_floor sk_make(set_locals ls(dec_clock u))y(w2n hp)w(proj1 Mu)eq_refl eq_refl eq_refl Heap Ev')].
- intros p u f args b ls rt w y Name Here At Iu Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Edge:reached clear_storage en b(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Kind:storage_clear_summarized_call f=true).
{ unfold storage_call in Name;apply orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(storage_site_packet en u p f args hp M P Hp Iu At Here Kind)as(Pu & Cells).
pose proof(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)as Pe.
destruct(packet_pointers O ws item bs pl rows n bo arr tx log buf msg fence first _ Pe)as(_ & Te).
unfold storage_call in Name;apply orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
+ pose proof(proj1(entry_shape u _ args b ls rt _ _ _(proj1 Mu)Enter(proj1 storage_decls)))as ->.
destruct(clear_storage_set_operands en _ tx(proj1 M)Edge Te)as(tab & key & _ & Field & T & Ky & V).
pose proof(reached_mark_key en _(block_key_address bs)(proj1 M)Sk ltac:(pose proof(w2n_lt tx);lia)Edge)as Ky2.
exact(setter_sites O ws item bs pl rows n bo arr tx log buf msg fence first(set_locals ls(dec_clock u))(proj1 Mu)Pe
(storage_set_operands O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ _ tab Pe Field T Ky2 V)).
+ pose proof(proj1(entry_shape u _ args b ls rt _ _ _(proj1 Mu)Enter(proj2(proj2 storage_decls))))as ->.
destruct(clear_storage_delete_operands en _ tx(proj1 M)Edge Ts)as(tab & key & _ & Field & T & Ky).
refine(jdel_sites O ws item bs pl rows n bo arr tx log buf msg fence first Layout(set_locals ls(dec_clock u))y key tab w(entry_mapped u ls Mu)Pe _ T Ky Ev).
rewrite <-Field;exact(Cells 32 ltac:(lia)).
- intros;discriminate.
- split;[intros;reflexivity|exists hp;exact(conj Hp(conj(N.le_refl _)Lim))].
Qed.

Lemma account_operand (en u:S) key f args b ls rt b0 (N:nat):
addr_first args=true ->Nat.eqb(List.length args)N=true ->
FLOOKUP guest_table f=Some(match N with 1%nat=>[(strlit "addr",One)]|_=>[(strlit "addr",One);(strlit "a",One)] end,(b0,One)) ->
N=1%nat \/N=2%nat ->mapped u ->Key en key ->
inv O ws item bs pl rows n bo arr tx log buf msg fence first en key u ->QJ.entry_call u f args b ls rt ->
b=b0 /\mapped(set_locals ls(dec_clock u)) /\Pk(set_locals ls(dec_clock u)) /\Key(set_locals ls(dec_clock u))key /\
has_word(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros First Len Fn Two Mu K Iu Enter;apply Nat.eqb_eq in Len.
destruct(addr_entry u f args b ls rt b0 key _(proj1 Mu)Fn
ltac:(destruct Two as[->| ->];[left;split;[reflexivity|exact Len]|right;exists(strlit "a");split;[reflexivity|split;[intro E;discriminate E|exact Len]]])
First(proj2(proj2 Iu))Enter)as(-> & A & _).
split;[reflexivity|split;[exact(entry_mapped u ls Mu)|split;[exact(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first u ls(proj1 Iu))|split;[|exact A]]]].
exact(entry_key bs tx log msg fence first u ls key(inv_key O ws item bs pl rows n bo arr tx log buf msg fence first en key u K Iu)).
Qed.

Theorem destroy_account_rule (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->Rule destroy_account en.
Proof.
intros M P K A.
refine(body_rule O ws item bs pl rows n bo arr tx log buf msg fence first en key destroy_account no_prog no_prog destroy_call no_name M P A
(proj1(andb_prop _ _(proj1(proj2 account_walks))))(proj2(andb_prop _ _(proj1(proj2 account_walks))))
ltac:(intros;discriminate)ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold destroy_call in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0 & First) & Len)|((F0 & First) & Len)];
apply bool_decide_spec in F0;subst f.
- destruct(account_operand en u key _ args b ls rt clear_storage 1 First Len(proj1(proj2(proj2 account_decls)))(or_introl eq_refl)Mu K Iu Enter)
as(-> & Me & Pe & _).
exact(destroy_storage_rule _ Me Pe).
- destruct(account_operand en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)
as(-> & Me & Pe & Ke & Ae).
exact(set_account_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
Qed.

Theorem commit_rule (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->Rule commit en.
Proof.
intros M P K A.
refine(body_rule O ws item bs pl rows n bo arr tx log buf msg fence first en key commit no_prog no_prog commit_call no_name M P A
(proj1(andb_prop _ _(proj2(proj2 account_walks))))(proj2(andb_prop _ _(proj2(proj2 account_walks))))
ltac:(intros;discriminate)ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold commit_call in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0 & First) & Len)|((F0 & First) & Len)];
apply bool_decide_spec in F0;subst f.
- destruct(account_operand en u key _ args b ls rt destroy_account 1 First Len(proj1(proj2(proj2(proj2 account_decls))))(or_introl eq_refl)Mu K Iu Enter)
as(-> & Me & Pe & Ke & Ae).
exact(destroy_account_rule _ key Me Pe Ke Ae).
- destruct(account_operand en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)
as(-> & Me & Pe & Ke & Ae).
exact(set_account_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
Qed.
End Destroy.
End QacD.

Module Qaa4.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD.
Import Qg4 Qdb Qay Qbc Qbp.
Section Phase.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.

Lemma packet_locals (w:S) l:Pk w ->Pk(set_locals l w).
Proof. exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first w(set_locals l w)eq_refl eq_refl eq_refl). Qed.
Lemma keep_locals (s w:S) l:keep s w ->keep s(set_locals l w).
Proof. intro K;exact(keep_trans bs tx log msg fence first s w(set_locals l w)K(keep_refl bs tx log msg fence first w(set_locals l w)eq_refl eq_refl eq_refl)). Qed.

 
Definition phase (p:prog 64)(s:S):Prop:=
(~stopped(fst(evaluate(p,s))) ->forall q t,reached p s q t ->site_mark q=true ->good q t) /\
(forall v z,evaluate(p,s)=(Some(panSem.Return v),z) ->Pk z /\keep s z).



Section Tail.
Variables (K:list mlstring)(leaf cut:prog 64->bool)(effectb nested:funname->list(exp 64)->bool)(p:prog 64)(s:S)(L:S->Prop).


End Tail.







 
Lemma packet_heap_keep (s t:S) hp top:Pk s ->table_heap_frame s t hp top ->
(forall k,List.In k name_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Pk t /\keep s t.
Proof.
intros P H Names;split;[exact(packet_heap O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top P H Names)|].
intros X RX;split;[exact(proj1(relocation_heap s t bs tx msg fence first hp top H X RX))|].
intros b len I _ p W;apply(table_older_words _ _ _ _ H).
destruct RX as(hq & _ & _ & _ & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(eq_trans(eq_sym(table_heap_before _ _ _ _ H))Hq)as E;injection E as <-.
destruct(Fit b len I)as(_ & _ & End);unfold contained_word in W;lia.
Qed.
End Phase.
End Qaa4.

Module Qadj.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4.
Import Qg4 Qdb Qay Qbc Qbp Qdq Qe9 Qcr Qa3 QanQ Qmw QfE.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation prestate:=(function_body guestFn_get_pre_state_account_optional).
Local Abbreviation get_account:=(function_body guestFn_get_account).
Definition lookup_leaf(p:prog 64):bool:=match p with panLang.Call(Some(None,None))f args=>
bool_decide(f=strlit "htab_set")&&matches_table transaction_reads args|_=>false end.
Definition lookup_helper(f:funname)(args:list(exp 64)):=addr_first args&&Nat.eqb(List.length args)1.
Definition lookup_nested(names:list funname)(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=strlit "htab_set")then matches_table transaction_reads args||matches_table block_reads args else
existsb(fun g=>bool_decide(f=g))names&&lookup_helper f args.
Definition lookup_effect(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=strlit "record_pre_state_read")then lookup_helper f args else
if bool_decide(f=strlit "htab_get")then true else false.
Example lookup_walks:
(let ok:=fun names=>walk[strlit "addr"]site_mark plain lookup_leaf no_prog lookup_effect(lookup_nested names)in
ok[]record_read=true /\ok[strlit "record_pre_state_read"]prestate=true /\ok[strlit "get_pre_state_account_optional"](after_account_mark query)=true) /\
arithmetic_reader 10(strlit "htab_get")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example lookup_decls:
FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(record_read,One)) /\
FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(prestate,One)) /\
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(query,One)) /\
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(get_account,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Section Lookup.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.

Lemma entry_keep (u z:S) ls:history_relocation_step log(set_locals ls(dec_clock u))z bs tx msg fence first ->history_relocation_step log u z bs tx msg fence first.
Proof. exact(keep_trans bs tx log msg fence first u(set_locals ls(dec_clock u))z(keep_refl bs tx log msg fence first u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl)). Qed.
Lemma mark_call_sites (u:S) key args b ls rt:mapped u ->Pk u ->Key u key ->has_word u(strlit "addr")key ->
matches_table transaction_reads args||matches_table block_reads args=true ->
QJ.entry_call u(strlit "htab_set")args b ls rt ->
forall q t,reached b(set_locals ls(dec_clock u))q t ->site_mark q=true ->good q t.
Proof.
intros M P K A Match Enter.
assert(Fields:exists field,(field=transaction_reads \/field=block_reads) /\args=table_arguments field).
{ apply orb_true_iff in Match as[H|H];apply matched_arguments in H;eauto. }
destruct Fields as(field & Kind & ->).
destruct(account_setter_entry u field b ls rt(proj1 M)Enter)as(-> & holder & tab & k & Entry & Arg).
set(e:=set_locals ls(dec_clock u))in *.
pose proof(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first u ls P)as Pe.
pose proof(entry_key bs tx log msg fence first u ls key K)as Ke.
destruct(packet_pointers O ws item bs pl rows n bo arr tx log buf msg fence first e Pe)as(Bs & Ts).
refine(setter_sites O ws item bs pl rows n bo arr tx log buf msg fence first e(proj1 M)Pe _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Entry,Arg;
destruct Entry as(G & _ & Cell & T & Ky & V);unfold has_word in A,Arg;rewrite A in Arg;injection Arg as <-.
- rewrite Ts in G;injection G as <-.
exact(mark_set_operands O ws item bs pl rows n bo arr tx log buf msg fence first e key _ tab Pe Ke(or_introl Cell)T Ky V).
- rewrite Bs in G;injection G as <-.
exact(mark_set_operands O ws item bs pl rows n bo arr tx log buf msg fence first e key _ tab Pe Ke(or_intror Cell)T Ky V).
Qed.

Lemma lookup_walk names (en:S) key body:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->
walk[strlit "addr"]site_mark plain lookup_leaf no_prog lookup_effect(lookup_nested names)body=true ->
(forall f args,List.In f names ->lookup_helper f args=true ->forall u b ls rt,mapped u ->Inv en key u ->
QJ.entry_call u f args b ls rt ->forall v z,evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
forall q t,reached b(set_locals ls(dec_clock u))q t ->site_mark q=true ->good q t) ->
~stopped(fst(evaluate(body,en))) ->forall q t,reached body en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A Walk Helper Calm q t.
assert(Same:forall s t:S,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "addr"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->Inv en key s ->Inv en key t).
{ intros s u D Dm B Loc (Ps & Ks & As).
split;[exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first s u D Dm B Ps)|].
split;[exact(keep_trans bs tx log msg fence first en s u Ks(keep_refl bs tx log msg fence first s u D Dm B))|unfold has_word;rewrite Loc by(left;reflexivity);exact As]. }
refine(walk_sound[strlit "addr"]site_mark plain lookup_leaf no_prog lookup_effect(lookup_nested names)body en(Inv en key)good
(proj1 M)(proj1 site_mark_checks)Same _ _ _ _ body Walk en q t(reached_root _ _)Calm _).
- intros p s u Leaf At Is Run.
destruct p;try discriminate Leaf;destruct o as[[[dst|][h|]]|];try discriminate Leaf.
cbn[lookup_leaf]in Leaf;apply andb_true_iff in Leaf as(F0 & Args);apply bool_decide_spec in F0;subst m.
apply matched_arguments in Args;subst l.
destruct Is as(Ps & Ks & As).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(packet_tx_mark O ws item bs pl rows n bo arr tx log buf msg fence first Layout s u key Ms Ps
(packet_key_keep bs tx log msg fence first en s key Ks K)As Run)as(Pu & Ku).
split;[exact Pu|split;[exact(keep_trans bs tx log msg fence first en s u Ks Ku)|]].
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(_ & _ & _ & _ & _ & w & _ & _ & _ & _ & ->);exact As.
- intros p u f args b ls rt v z Eff Here At Iu Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold lookup_effect in Eff.
destruct(bool_decide(f=strlit "record_pre_state_read"))eqn:F1.
+ apply bool_decide_spec in F1;subst f;unfold lookup_helper in Eff;apply andb_true_iff in Eff as(First & Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt record_read 1 First Len
(proj1 lookup_decls)(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
destruct(packet_block_mark O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ z key v Me Pe Ke Ae Ev)as(Pz & Kz).
split;[exact(packet_locals O ws item bs pl rows n bo arr tx log buf msg fence first z(locals u)Pz)|].
split;[|exact(proj2(proj2 Iu))].
refine(keep_locals bs tx log msg fence first en z(locals u)(keep_trans bs tx log msg fence first en u z(proj1(proj2 Iu))(entry_keep u z ls Kz))).
+ destruct(bool_decide(f=strlit "htab_get"))eqn:F2;[|discriminate Eff].
apply bool_decide_spec in F2;subst f.
pose proof Enter as(vs & _ & Look & _).
pose proof(arithmetic_reader_sound 10 _(proj2 lookup_walks)vs b ls rt ltac:(rewrite <-(proj1 Mu);exact Look) _ _ _ (proj1 Mu:code(set_locals ls(dec_clock u))=guest_table)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & B & _).
exact(Same u(set_locals(locals u)z)D Dm B(fun _ _=>eq_refl)Iu).
- intros p u f args b ls rt v z N Here At Iu Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold lookup_nested in N;destruct(bool_decide(f=strlit "htab_set"))eqn:F0.
+ apply bool_decide_spec in F0;subst f.
exact(mark_call_sites u key args b ls rt Mu(proj1 Iu)(inv_key O ws item bs pl rows n bo arr tx log buf msg fence first en key u K Iu)(proj2(proj2 Iu))N Enter).
+ apply andb_true_iff in N as(I & Good);apply existsb_exists in I as(g & I & E);apply bool_decide_spec in E;subst g.
exact(Helper f args I Good u b ls rt Mu Iu Enter v z Ev).
- intros;discriminate.
- exact(conj P(conj(keep_refl bs tx log msg fence first en en eq_refl eq_refl eq_refl)A)).
Qed.

Lemma record_read_sites (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->
~stopped(fst(evaluate(record_read,en))) ->forall q t,reached record_read en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A;refine(lookup_walk[]en key record_read M P K A(proj1(proj1 lookup_walks))_).
intros f args [].
Qed.
Lemma prestate_sites (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->
~stopped(fst(evaluate(prestate,en))) ->forall q t,reached prestate en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A;refine(lookup_walk[strlit "record_pre_state_read"]en key prestate M P K A(proj1(proj2(proj1 lookup_walks)))_).
intros f args [<-|[]] Good u b ls rt Mu Iu Enter v z Ev;apply andb_true_iff in Good as(First & Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt record_read 1 First Len
(proj1 lookup_decls)(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
exact(record_read_sites _ key Me Pe Ke Ae(return_unstopped _ _ _ _ Ev)).
Qed.
Lemma query_tail_sites (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->
~stopped(fst(evaluate(after_account_mark query,en))) ->forall q t,reached(after_account_mark query)en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A;refine(lookup_walk[strlit "get_pre_state_account_optional"]en key(after_account_mark query)M P K A(proj2(proj2(proj1 lookup_walks)))_).
intros f args [<-|[]] Good u b ls rt Mu Iu Enter v z Ev;apply andb_true_iff in Good as(First & Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt prestate 1 First Len
(proj1(proj2 lookup_decls))(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
exact(prestate_sites _ key Me Pe Ke Ae(return_unstopped _ _ _ _ Ev)).
Qed.

 
Theorem query_sites (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->
~stopped(fst(evaluate(query,en))) ->forall q t,reached query en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A Calm q t At Mark.
rewrite(proj1 installed_account_marks)in At,Calm.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(x & u & Edge & Tail)].
- rewrite <-(proj1 installed_account_marks);exact(good_query O ws item bs pl rows n bo arr tx log buf msg fence first en key P K A).
- inversion Edge;subst.
+ destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(y & w & Inner & Rest)];[vm_compute in Mark;discriminate Mark|].
unfold mark_read_call in Inner;inversion Inner;subst.
match goal with E:QJ.entry_call ?w0 _ ?args ?b ?ls ?rt |- _=>
refine(mark_call_sites w0 key args b ls rt M P K A _ E q t Rest Mark);vm_compute;reflexivity end.
+ match goal with E:evaluate(_,en)=(None,u) |- _=>rename E into Run end.
destruct(packet_tx_mark O ws item bs pl rows n bo arr tx log buf msg fence first Layout en u key M P K A Run)as(Pu & Ku).
assert(Au:has_word u(strlit "addr")key)by(destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(_ & _ & _ & _ & _ & w & _ & _ & _ & _ & ->);exact A).
refine(query_tail_sites u key(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ _)Edge))Pu(packet_key_keep bs tx log msg fence first en u key Ku K)Au _ q t Tail Mark).
intro B;apply Calm;refine(child_stopped _ _ _ _ _ Edge B);reflexivity.
Qed.
End Lookup.
End Qadj.

Module Q3C.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qf3 Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj.
Import Qg4 Qdb Qay Qbc Qbp Qmw Qn7 QUH QbbM Qbk Qae Qt5 QbCn QYl Qhv Qav QcZ Qi4 Qdq.
Local Abbreviation get_account:=(function_body guestFn_get_account).
Local Abbreviation create:=(function_body guestFn_create_ether).
Local Abbreviation clear_account:=(function_body guestFn_clear_account_preserving_balance).
Local Abbreviation copy_body:=(function_body guestFn_acct_copy).

Lemma assigned_exit f dst args (s:S) r t:evaluate(panLang.Call(Some(Some(Local,dst),None))f args,s)=(r,t) ->
(forall v,r<>Some(panSem.Return v)) /\
(r=None ->exists b ls rt v u,QJ.entry_call s f args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\t=set_var dst v(set_locals(locals s)u)).
Proof.
intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Run as <- <-;split;intros;discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|injection Run as <- <-;split;intros;discriminate].
destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;split;intros;discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];
repeat match type of Run with context[if ?c then _ else _]=>destruct c end;
injection Run as <- <-;split;intros;try discriminate.
exists b,ls,rt,v,u;split;[exact(ex_intro _ vs(conj Args(conj Look Tick)))|split;[exact B|reflexivity]].
Qed.
Lemma plain_call_exit f args (s:S) r t:evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->~stopped r ->
r=None /\exists b ls rt v u,QJ.entry_call s f args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\t=set_locals(locals s)u.
Proof.
intros Run Calm;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Run as <- <-;contradiction(Calm Logic.I)].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|injection Run as <- <-;contradiction(Calm Logic.I)].
destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction(Calm Logic.I)|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];
repeat match type of Run with context[if ?c then _ else _]=>destruct c end;
injection Run as <- <-;try contradiction(Calm Logic.I).
split;[reflexivity|exists b,ls,rt,v,u;split;[exact(ex_intro _ vs(conj Args(conj Look Tick)))|split;[exact B|reflexivity]]].
Qed.

Definition acct_empty_leaf(p:prog 64):bool:=match p with panLang.Call(Some(Some(Local,dst),None))f []=>
bool_decide(f=strlit "acct_empty")&&bool_decide(dst=strlit "a")|_=>false end.
Definition query_call(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "get_account_optional")&&lookup_helper f args.
Definition account_calls(f:funname)(args:list(exp 64)):=
if bool_decide(f=strlit "get_account")then lookup_helper f args else bool_decide(f=strlit "destroy_storage").
Definition commits(p:prog 64):bool:=match p with
Seq(panLang.Call(Some(None,None))f [Var Local x;Var Local y])(panLang.Return(panLang.Const _))=>
bool_decide(f=strlit "modify_state_commit")&&bool_decide(x=strlit "addr")&&bool_decide(y=strlit "a")|_=>false end.
Definition account_store(p:prog 64):bool:=match p with
panLang.Store(Op asm.Add[Var Local a;panLang.Const off])_=>bool_decide(a=strlit "a")&&(w2n off<=?56)|_=>false end.
Definition copied(p:prog 64):bool:=match p with Seq((panLang.Call(Some(Some(Local,dst),None))f [Var Local _])as c)q=>
bool_decide(f=strlit "acct_copy")&&bool_decide(dst=strlit "a")&&negb(site_mark p)&&excludes_site site_mark plain c&&
walk[strlit "addr";strlit "a"]site_mark plain account_store commits(calm_effect(fun _ _=>false)no_name)(fun _ _=>false)q&&
exits[strlit "addr";strlit "a"]account_store commits(calm_effect(fun _ _=>false)no_name)q|_=>false end.
Example credit_walks:
(walk[strlit "addr"]site_mark plain acct_empty_leaf no_prog(calm_effect query_call no_name)query_call get_account=true /\
exits[strlit "addr"]acct_empty_leaf no_prog(calm_effect query_call no_name)get_account=true) /\
forallb(fun p=>walk[strlit "addr"]site_mark plain no_prog copied(calm_effect account_calls no_name)account_calls p &&
exits[strlit "addr"]no_prog copied(calm_effect account_calls no_name)p)[create;clear_account]=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example credit_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(create,One)) /\
FLOOKUP guest_table(strlit "clear_account_preserving_balance")=Some([(strlit "addr",One)],(clear_account,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Credit.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Phase:=(phase O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
 
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\keep s t.
Definition at_prefix p s:=reached receipt_prefix caller p s /\reached QG.entry_call start p s.
Lemma prefix_inside p s q t:at_prefix p s ->reached p s q t ->at_prefix q t.
Proof. intros(A & B)Tail;exact(conj(reached_trans _ _ _ _ _ _ A Tail)(reached_trans _ _ _ _ _ _ B Tail)). Qed.
Lemma prefix_mapped p s:at_prefix p s ->mapped s.
Proof. exact(fun At=>path_mapped _ _ _ _ M0(proj2 At)). Qed.

Theorem query_rule (en:S) key:at_prefix query en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->Rule query en.
Proof.
intros At P K A v z Run.
split;[|exact(Query en key v z(proj1 At)P A K Run)].
exact(query_sites O ws item bs pl rows n bo arr tx log buf msg fence first Layout en key(prefix_mapped _ _ At)P K A(return_unstopped _ _ _ _ Run)).
Qed.

Theorem get_account_rule (en:S) key:at_prefix get_account en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->Rule get_account en.
Proof.
intros Here0 P K A.
pose proof(prefix_mapped _ _ Here0)as M.
refine(body_rule O ws item bs pl rows n bo arr tx log buf msg fence first en key get_account acct_empty_leaf no_prog query_call no_name M P A
(proj1(proj1 credit_walks))(proj2(proj1 credit_walks))_ ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
- intros p s t Leaf At (Ps & Ks & As) Run.
destruct p;try discriminate Leaf;destruct o as[[[[[] dst]|][h|]]|];try discriminate Leaf;destruct l;try discriminate Leaf.
cbn[acct_empty_leaf]in Leaf;apply andb_true_iff in Leaf as(F0 & D0);apply bool_decide_spec in F0,D0;subst.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Ps as((RM & _) & _);pose proof Layout as(_ & _ & _ & _ & _ & Sponge & _).
destruct RM as(hp & old & fresh & warm & Ptr & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
pose proof(proj2(prefix_inside _ _ _ _ Here0 At))as Src.
destruct(returning_empty_account_heap_frame start s t hp M0 Base Src Ptr Al Lim ltac:(lia) Run)as(top & Hf & _).
destruct(packet_heap_keep O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top Ps Hf)as(Pt & Kt).
{ intros k I;refine(empty_globals s t Ms Run k _);cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I. }
split;[exact Pt|split;[exact(keep_trans bs tx log msg fence first en s t Ks Kt)|]].
destruct(proj2(assigned_exit _ _ _ _ _ _ Run)eq_refl)as(b & ls & rt & w & u & _ & _ & ->).
unfold has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact As].
- intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold query_call in Name;apply andb_true_iff in Name as(F0 & Good);apply bool_decide_spec in F0;subst f.
apply andb_true_iff in Good as(First & Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt query 1 First Len
(proj1(proj2(proj2 lookup_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
refine(query_rule _ key _ Pe Ke Ae).
refine(prefix_inside _ _ _ _ Here0 _);eapply reached_child;[exact At|].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
Qed.

 
Local Definition copied_account (z:S) hp top key (s:S):=
table_heap_frame z s hp top /\(forall k,List.In k name_keys ->FLOOKUP(globals s)k=FLOOKUP(globals z)k) /\
has_word s(strlit "addr")key /\has_word s(strlit "a")hp.

Lemma commit_tail_phase (s:S) key p:mapped s ->Pk s ->Key s key ->has_word s(strlit "addr")key ->commits p=true ->Phase p s.
Proof.
intros M P K A Shape.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[dst|][h|]]|];try discriminate Shape;
destruct l as[|e1[|e2[|]]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape;
try(destruct e2;try discriminate Shape;destruct v;try discriminate Shape);destruct p2;try discriminate Shape;destruct e;try discriminate Shape.
rename w into ret0;cbn[commits]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as((F0 & X) & Y);apply bool_decide_spec in F0,X,Y;subst.
assert(Enters:forall b ls rt,QJ.entry_call s(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt ->
b=commit /\Rule commit(set_locals ls(dec_clock s))).
{ intros b ls rt Enter.
destruct(addr_entry s _ [Var Local(strlit "addr");Var Local(strlit "a")] b ls rt commit key _(proj1 M)(proj2(proj2(proj2(proj2 account_decls))))
ltac:(right;exists(strlit "a");split;[reflexivity|split;[intro E;discriminate E|reflexivity]])eq_refl A Enter)as(-> & Ae & _).
split;[reflexivity|].
exact(commit_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key(entry_mapped s ls M)
(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first s ls P)(entry_key bs tx log msg fence first s ls key K)Ae). }
set(c:=panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) in *.
assert(Body:forall r u,evaluate(c,s)=(r,u) ->~stopped r ->r=None /\Pk u /\keep s u).
{ intros r u Run Calm;destruct(plain_call_exit _ _ _ _ _ Run Calm)as(-> & b & ls & rt & v & y & Enter & Ev & ->).
split;[reflexivity|];destruct(Enters b ls rt Enter)as(-> & R);destruct(R v y Ev)as(_ & Pw & Kw).
split;[exact(packet_locals O ws item bs pl rows n bo arr tx log buf msg fence first y _ Pw)|].
exact(keep_locals bs tx log msg fence first s y _(entry_keep bs tx log msg fence first s y ls Kw)). }
split.
- intros Calm q t At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(x & u & Edge & Tail)];[vm_compute in Mark;discriminate Mark|].
inversion Edge;subst.
+ destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(y & w & Inner & Rest)];[vm_compute in Mark;discriminate Mark|].
assert(CalmC:~stopped(fst(evaluate(c,u)))).
{ intro B;apply Calm;refine(child_stopped _ _ _ _ _ Edge B);reflexivity. }
unfold c in Inner;inversion Inner;subst.
match goal with E:QJ.entry_call u _ _ y ?ls ?rt |- _=>destruct(Enters y ls rt E)as(-> & R);
destruct(evaluate(c,u))as[rc uc]eqn:Ec;destruct(plain_call_exit _ _ _ _ _ Ec CalmC)as(_ & b' & ls' & rt' & v' & w' & E' & Ev' & _);
destruct E as(vs1 & A1 & L1 & _);destruct E' as(vs2 & A2 & L2 & _);rewrite A1 in A2;injection A2 as <-;rewrite L1 in L2;injection L2 as <- <- <-;
exact(proj1(R v' w' Ev')q t Rest Mark) end.
+ destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(y & w & Inner & _)];[vm_compute in Mark;discriminate Mark|inversion Inner].
- intros v z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[r u]eqn:E.
assert(Calm:~stopped r).
{ intro B;destruct r as[r|];[|exact B];injection Run as -> <-;exact B. }
destruct(Body r u eq_refl Calm)as(-> & Pu & Ku).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_);[|discriminate Run];injection Run as _ <-.
split;[exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first u(empty_locals u)eq_refl eq_refl eq_refl Pu)|].
exact(keep_trans bs tx log msg fence first s u(empty_locals u)Ku(keep_refl bs tx log msg fence first u(empty_locals u)eq_refl eq_refl eq_refl)).
Qed.

 
Definition anchored(a:S)(p:prog 64)(s:S):Prop:=
(~stopped(fst(evaluate(p,s))) ->forall q t,reached p s q t ->site_mark q=true ->good q t) /\
(forall v z,evaluate(p,s)=(Some(panSem.Return v),z) ->Pk z /\keep a z).
Section Tail.
Variables (K:list mlstring)(leaf cut:prog 64->bool)(effectb nested:funname->list(exp 64)->bool)(p:prog 64)(a s:S)(L:S->Prop).
Theorem anchored_walk:mapped s ->L s ->
(forall t,L t ->Pk t /\keep a t) ->
walk K site_mark plain leaf cut effectb nested p=true ->exits K leaf cut effectb p=true ->
(forall u t,memory_globals t=memory_globals u ->memaddrs t=memaddrs u ->be t=be u ->
(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals u)k) ->L u ->L t) ->
(forall q u t,leaf q=true ->reached p s q u ->L u ->evaluate(q,u)=(None,t) ->L t) ->
(forall q u f args b ls rt v t,effectb f args=true ->calls_here q f args ->reached p s q u ->L u ->
QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->
L(set_locals(locals u)t)) ->
(forall q u f args b ls rt,nested f args=true ->calls_here q f args ->reached p s q u ->L u ->
QJ.entry_call u f args b ls rt ->forall v z,evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
forall q0 t0,reached b(set_locals ls(dec_clock u))q0 t0 ->site_mark q0=true ->good q0 t0) ->
(forall q u,cut q=true ->reached p s q u ->L u ->Phase q u) ->
anchored a p s.
Proof.
intros M Init Out Walk Exits Same Leaves Effects Nested Cut.
split.
- intros Calm q t.
refine(walk_sound K site_mark plain leaf cut effectb nested p s L good(proj1 M)(proj1 site_mark_checks)
Same Leaves Effects _ _ p Walk s q t(reached_root _ _)Calm Init).
+ intros q0 u f args b ls rt v z N Here At Lu Enter Ev;exact(Nested q0 u f args b ls rt N Here At Lu Enter v z Ev).
+ intros q0 u C At Good Lu;exact(proj1(Cut q0 u C At Lu)Good).
- intros v z Run.
refine(exits_sound K leaf cut effectb p s L(fun t=>Pk t /\keep a t)Same _ Out Leaves Effects _ p Exits s z v(reached_root _ _)Init Run).
+ intros u t D Dm B (Pu & Ku).
split;[exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first u t D Dm B Pu)|].
exact(keep_trans bs tx log msg fence first a u t Ku(keep_refl bs tx log msg fence first u t D Dm B)).
+ intros q u w t C At Lu Ev;destruct(proj2(Cut q u C At Lu)w t Ev)as(Pt & Kt).
exact(conj Pt(keep_trans bs tx log msg fence first a u t(proj2(Out u Lu))Kt)).
Qed.
End Tail.
Lemma anchored_seq c q s:code s=guest_table ->excludes_site site_mark plain c=true ->
(forall v t,evaluate(c,s)<>(Some(panSem.Return v),t)) ->site_mark(Seq c q)=false ->
(forall u,evaluate(c,s)=(None,u) ->anchored s q u) ->Phase(Seq c q)s.
Proof.
intros C Off Plain Unmarked Next;split.
- intros Calm q0 t At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(x & u & Edge & Tail)];[congruence|].
inversion Edge;subst.
+ pose proof(excluded_reach site_mark plain(proj1 site_mark_checks)_ _ _ _ C Off Tail);congruence.
+ match goal with E:evaluate(c,s)=(None,u) |- _=>refine(proj1(Next u E)_ q0 t Tail Mark) end.
intro B;apply Calm;refine(child_stopped _ _ _ _ _ Edge B);reflexivity.
- intros v z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[res|]u]eqn:E.
+ injection Run as -> ->;contradiction(Plain v z eq_refl).
+ exact(proj2(Next u eq_refl)v z Run).
Qed.

 
Lemma copied_tail (s u:S) hp top key q:mapped u ->Pk s ->Key s key ->copied_account s hp top key u ->w2n hp+56<=w2n heap_limit ->
walk[strlit "addr";strlit "a"]site_mark plain account_store commits(calm_effect(fun _ _=>false)no_name)(fun _ _=>false)q=true ->
exits[strlit "addr";strlit "a"]account_store commits(calm_effect(fun _ _=>false)no_name)q=true ->anchored s q u.
Proof.
intros M P K Init Room Walk Exits.
assert(Out:forall t,copied_account s hp top key t ->Pk t /\keep s t).
{ intros t (H & Names & _);exact(packet_heap_keep O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top P H Names). }
assert(Same:forall x t:S,memory_globals t=memory_globals x ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "addr";strlit "a"] ->FLOOKUP(locals t)k=FLOOKUP(locals x)k) ->copied_account s hp top key x ->copied_account s hp top key t).
{ intros x t D Dm B Loc (H & Names & A1 & A2).
pose proof(f_equal fst D:memory t=memory x)as Mem;pose proof(f_equal snd D:globals t=globals x)as G.
split;[|split;[rewrite G;exact Names|split;unfold has_word;rewrite Loc by(cbn;auto);assumption]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold heap_ptr_at in *;rewrite ?G,?Mem,?Dm,?B;assumption. }
refine(anchored_walk[strlit "addr";strlit "a"]account_store commits(calm_effect(fun _ _=>false)no_name)(fun _ _=>false)q s u(copied_account s hp top key)
M Init Out Walk Exits Same _ _ ltac:(intros;discriminate)_).
- intros p x t Leaf At (H & Names & A1 & A2) Run.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct p;try discriminate Leaf;destruct e;try discriminate Leaf;destruct b;try discriminate Leaf;
destruct l as[|e1[|e2[|]]];try discriminate Leaf;destruct e1;try discriminate Leaf;destruct v;try discriminate Leaf;destruct e2;try discriminate Leaf.
cbn[account_store]in Leaf;apply andb_true_iff in Leaf as(N0 & Off);apply bool_decide_spec in N0;apply N.leb_le in Off;subst.
destruct(store_above_frame x t _ _ Run(proj2 Mx))as(Lo & G & Dm & B & Mem).
split;[|split;[rewrite G;exact Names|unfold has_word;rewrite Lo;exact(conj A1 A2)]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold heap_ptr_at in *;rewrite ?G,?Dm,?B;try assumption.
intros y Low;rewrite <-(H9 y Low);apply Mem;intros dst Ev.
cbn[eval extra.OPT_MMAP]in Ev;unfold has_word in A2;rewrite A2 in Ev.
change(Some(ValWord(hp+(w+n2w 0))%w)=Some(ValWord dst))in Ev;rewrite(proj1 WORD_ADD_0)in Ev.
assert(E:dst=(hp+w)%w)by(injection Ev;intro E;exact(eq_sym E));clear Ev;subst dst.
pose proof(w2n_lt heap_limit)as Small;rewrite wadd by lia;lia.
- intros p x f args b ls rt v t Eff Here At Ix Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold calm_effect in Eff;cbn[no_name]in Eff;rewrite orb_false_r in Eff;cbn in Eff.
pose proof Enter as(vs & _ & Look & _).
pose proof(arithmetic_reader_sound 10 f Eff vs b ls rt ltac:(rewrite <-(proj1 Mx);exact Look) _ _ _ (proj1 Mx:code(set_locals ls(dec_clock x))=guest_table)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & B & _).
exact(Same x(set_locals(locals x)t)D Dm B(fun _ _=>eq_refl)Ix).
- intros p x C At Ix;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Out x Ix)as(Px & Kx).
exact(commit_tail_phase x key p Mx Px(packet_key_keep bs tx log msg fence first s x key Kx K)(proj1(proj2(proj2 Ix)))C).
Qed.

Lemma copy_phase (s:S) key p:mapped s ->Pk s ->Key s key ->has_word s(strlit "addr")key ->copied p=true ->Phase p s.
Proof.
intros M P K A Shape.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[[[] dst]|][h|]]|];try discriminate Shape;
destruct l as[|e1[|]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape.
cbn[copied]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as(((((F0 & X) & Un) & Off) & Walk) & Exits);
apply bool_decide_spec in F0,X;apply negb_true_iff in Un;subst.
refine(anchored_seq _ _ s(proj1 M)Off _ Un _).
- intros v t E;exact(proj1(assigned_exit _ _ _ _ _ _ E)v eq_refl).
- intros u Run;destruct(proj2(assigned_exit _ _ _ _ _ _ Run)eq_refl)as(b & ls & rt & v & w & Enter & Ev & Eu).
destruct(entry_shape s _ _ b ls rt _ _ _(proj1 M)Enter(proj1 credit_decls))as(-> & _).
pose proof P as((RM & _) & _);destruct RM as(hp & old & fresh & warm & Ptr & Al & Lim & _).
destruct(acct_copy_range(set_locals ls(dec_clock s))w hp v M Ptr Lim Ev)as(-> & Span & G & Mem).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & B & _).
refine(copied_tail s u hp(heap_next hp(n2w 56))key _ _ P K _ _ Walk Exits);[subst u;exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Ev)(proj1 M))(eq_trans Dm(proj2 M)))| |lia].
assert(Gu:globals u=globals s|+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))))by(subst u;exact G).
assert(Other:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]. }
split;[|split;[|split]].
+ constructor.
* exact Ptr.
* unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
* exact(aligned_heap_next hp(n2w 56)).
* lia.
* apply Other;discriminate.
* apply Other;discriminate.
* subst u;exact Dm.
* subst u;exact B.
* intros y Low;subst u;exact(Mem y(or_introl Low)).
+ intros k I;apply Other;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I.
+ subst u;unfold has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A].
+ subst u;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
Qed.

Lemma account_body_rule (en:S) key p:List.In p[create;clear_account] ->at_prefix p en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->Rule p en.
Proof.
intros I0 Here0 P K A.
pose proof(prefix_mapped _ _ Here0)as M.
pose proof(proj2 credit_walks)as W;rewrite List.forallb_forall in W;specialize(W p I0);apply andb_true_iff in W as(Walk & Exits).
assert(CutPhase:forall q s,copied q=true ->reached p en q s ->Inv en key s ->Phase q s).
{ intros q s C At Is;exact(copy_phase s key q(path_mapped _ _ _ _ M At)(proj1 Is)(inv_key O ws item bs pl rows n bo arr tx log buf msg fence first en key s K Is)(proj2(proj2 Is))C). }
refine(body_rule O ws item bs pl rows n bo arr tx log buf msg fence first en key p no_prog copied account_calls no_name M P A Walk Exits
ltac:(intros;discriminate)ltac:(intros;discriminate)_ _ _).
- intros q u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Edge:at_prefix b(set_locals ls(dec_clock u))).
{ refine(prefix_inside _ _ _ _ Here0 _);eapply reached_child;[exact At|].
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
unfold account_calls in Name;destruct(bool_decide(f=strlit "get_account"))eqn:F0.
+ apply bool_decide_spec in F0;subst f;apply andb_true_iff in Name as(First & Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt get_account 1 First Len
(proj2(proj2(proj2 lookup_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
exact(get_account_rule _ key Edge Pe Ke Ae).
+ apply bool_decide_spec in Name;subst f.
destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2(proj2 account_decls))))as(-> & _).
exact(destroy_storage_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _(entry_mapped u ls Mu)
(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first u ls(proj1 Iu))).
- intros q s v t C At Is Run;exact(proj2(CutPhase q s C At Is)v t Run).
- intros q s C At Calm Is;exact(proj1(CutPhase q s C At Is)Calm).
Qed.
Theorem create_rule (en:S) key:at_prefix create en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->Rule create en.
Proof. exact(account_body_rule en key create(or_introl eq_refl)). Qed.
Theorem clear_rule (en:S) key:at_prefix clear_account en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->Rule clear_account en.
Proof. exact(account_body_rule en key clear_account(or_intror(or_introl eq_refl))). Qed.
End Credit.
End Q3C.

Module Qaej.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import QalL.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C.
Import Qg4 Qdb Qay Qbc Qbp Qi4 Qkj Qan.
Local Abbreviation create:=(function_body guestFn_create_ether).
Local Abbreviation clear_account:=(function_body guestFn_clear_account_preserving_balance).
Definition account_writer(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "create_ether")||bool_decide(f=strlit "clear_account_preserving_balance").
Definition store_leaf(p:prog 64):bool:=match p with panLang.Store _ _=>true|_=>false end.



Section Prefix.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.

 
Definition writer_entries:=forall p u f args b ls rt,account_writer f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->QJ.entry_call u f args b ls rt ->
Pk u /\exists key,Key u key /\has_word(set_locals ls(dec_clock u))(strlit "addr")key.

Lemma writer_rule p u f args b ls rt:account_writer f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->QJ.entry_call u f args b ls rt ->
Pk u ->forall key,Key u key ->has_word(set_locals ls(dec_clock u))(strlit "addr")key ->
rule O ws item bs pl rows n bo arr tx log buf msg fence first b(set_locals ls(dec_clock u)).
Proof.
intros Name Here At Enter P key K A.
assert(Here0:at_prefix start caller b(set_locals ls(dec_clock u))).
{ split.
- eapply reached_child;[exact At|].
destruct p;cbn[Qan.calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
- exact(reached_trans _ _ _ _ _ _ Root(before_mark_call_origins _ _ _ _ _ _ _ _ _ _ At Here Enter)). }
pose proof(path_mapped _ _ _ _ M0(proj2 Here0))as Me.
pose proof(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first u ls P)as Pe.
pose proof(entry_key bs tx log msg fence first u ls key K)as Ke.
unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
- destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Me:code u=guest_table)Enter(proj1(proj2 credit_decls)))as(-> & _).
exact(create_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key Here0 Pe Ke A).
- destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Me:code u=guest_table)Enter(proj2(proj2 credit_decls)))as(-> & _).
exact(clear_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key Here0 Pe Ke A).
Qed.






End Prefix.
End Qaej.

Module Q9n.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qd1 Qh3 QnM Qa2 Qb0 Qa3 Qb8 Qbe Qbi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej.
Import Q1b QhW QRU Qgy QyN Qdh Qdp Qv8.
Section Region.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
 
Theorem packet_advance_after (s t:S):
Pk s ->indexed_transfer_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
runtime_tables_owning t bs tx msg fence first O ->
(forall k,List.In k name_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,heap_ptr_at s hp ->exists top,heap_ptr_at t top /\w2n hp<=w2n top) ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
(forall b len a,instance_segments item b len ->w2n arr+128<=w2n b ->contained_word b len a ->memory t a=memory s a) ->
Pk t.
Proof.
intros P Ix Own Names Dom Byte Heap Early High.
pose proof(packet_ws_span _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s P)as(WsLow & WsTop).
pose proof(packet_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Layout P)as Pre.
destruct P as(_ & _ & (J & Cap & Sk) & (hp & H & Al & Lim & Low & C) & Place).
destruct Layout as(_ & _ & _ & _ & _ & _ & Seg & _).
destruct(Heap hp H)as(top & Top & Grow).
split;[exact Ix|split;[exact Own|split;[|split]]].
- unfold packet_names.
split;[rewrite Names by(cbn;tauto);exact J|split;[rewrite Names by(cbn;tauto);exact Cap|]].
unfold sk_key in *;rewrite Names by(cbn;tauto);exact Sk.
- destruct Own as(h & _ & _ & _ & Ptr & A & Max & _).
unfold heap_ptr_at in Ptr,Top;rewrite Top in Ptr;injection Ptr as <-.
exists top;refine(conj Top(conj A(conj Max(conj Low _)))).
refine(cache_regions_frame s t hp top ws item C Grow (Names (strlit "ws") ltac:(cbn;tauto)) Dom Byte _).
intros b len a Reg Cell;destruct Reg as[(-> & ->)|I].
+ apply Early;unfold contained_word in Cell;lia.
+ destruct(Seg b len I)as[Lo|Hi];[|exact(High b len a I Hi Cell)].
apply Early;[|unfold contained_word in Cell;lia].
pose proof C as(_ & _ & _ & Room & Ready).
pose proof(instance_segment_after_header s hp item Ready b len I);unfold contained_word in Cell;lia.
- refine(cache_placed_slab s t ws bs item _ pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Pre Place _).
intros a L U;apply Early;lia.
Qed.

Variable W:word 64->N->Prop.
 
Definition free_regions:=forall b len,W b len ->
(exists B L,O B L /\w2n B<=w2n b /\w2n b+len<=w2n B+L) /\w2n bs+80<=w2n b /\(w2n b+len<=w2n tx \/w2n msg+176<=w2n b) /\
forall c k,instance_segments item c k ->w2n arr+128<=w2n c ->segment_apart b len c k.
Definition outside (a:word 64):=forall b len,W b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a.
Hypothesis Free:free_regions.
Section Step.
Variables (s t:S)(hp stop:word 64).
Hypotheses (P:Pk s)(Ptr:heap_ptr_at s hp)(Stop:heap_ptr_at t stop)(Al:aligned 3 stop)(Span:w2n hp<=w2n stop<=w2n heap_limit).
Hypothesis Names:forall k,List.In k(strlit "bs"::strlit "ts"::name_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Hypotheses (Dom:memaddrs t=memaddrs s)(Byte:be t=be s).
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Hypothesis Write:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->outside a ->memory t a=memory s a.
Lemma after_frontier:w2n sponge_frontier<=w2n bs.
Proof. exact(proj1(proj2(proj2(proj2(proj2(proj2 Layout)))))). Qed.

Lemma outside_low a:w2n a+8<=w2n bs+80 ->outside a.
Proof. intros L b len I;destruct(Free b len I)as(_ & Lo & _);lia. Qed.
Lemma outside_high a:w2n tx<=w2n a ->w2n a+8<=w2n msg+176 ->outside a.
Proof. intros L U b len I;destruct(Free b len I)as(_ & _ & [Hi|Hi] & _);lia. Qed.
Lemma row_words r:reusable_instance_ready s hp r ->apart_from O r ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros Ready Away b len a Seg Cell;pose proof after_frontier as Front.
assert(Low:O(n2w 88)(w2n bs+80-88)).
{ apply(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layout)))))));left;left;left;right;right;right;right;right;split;reflexivity. }
pose proof(Away _ _ b len Low Seg)as Gap;unfold segment_apart in Gap;change(w2n(n2w 88:word 64))with 88 in Gap.
destruct Ready as(B & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live B Wide b len Seg)as(Lo88 & L24 & End).
apply Write;[unfold contained_word in Cell;lia|unfold contained_word in Cell;lia|].
intros c k I;destruct(Free c k I)as((Q & L & Own & Lo & Hi) & _).
specialize(Away Q L b len Own Seg);unfold segment_apart in Away;unfold contained_word in Cell;lia.
Qed.

 
Lemma slot_row base rs items r:List.Forall2(represents_block_row s base)rs items ->List.In r items ->
exists spec,List.In spec rs /\gas_cell s base(record_offset spec)=Word(table_address r).
Proof.
induction 1 as[|spec item0 rs0 items0 Row _ IH];intros [];[subst item0|].
- destruct Row as((_ & F0) & _);exists spec;split;[left;reflexivity|exact F0].
- destruct(IH ltac:(assumption))as(q & I & E);exists q;split;[right;exact I|exact E].
Qed.
Lemma row_at_slot base rs items spec v:List.Forall2(represents_block_row s base)rs items ->List.In spec rs ->
gas_cell s base(record_offset spec)=Word v ->exists r,List.In r items /\table_address r=v.
Proof.
intros Bind Member Field;destruct(row_binding_member s base rs items spec Bind Member)as(pre & r & post & E & ((_ & F0) & _)).
exists r;split;[rewrite E;apply in_elt|unfold gas_cell in Field;pose proof(eq_trans(eq_sym F0)Field)as X;injection X as X;exact X].
Qed.
Lemma slot_apart base rs q spec:
(base,rs)=(bs,block_rows++[account_index_table]) \/(base,rs)=(tx,tx_rows) \/(base,rs)=(msg,message_access_rows) ->
List.In spec rs ->gas_cell s base(record_offset spec)=Word(table_address q) ->reusable_instance_ready s hp q ->
apart_from O q.
Proof.
intros Which In0 Slot Row.
pose proof P as(_ & (h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & Warm & Gr & _ & Bounds) & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Hit:exists r,List.In r((old++fresh)++warm) /\table_address r=table_address q).
{ destruct Which as[E|[E|E]];injection E as -> ->.
- destruct(row_at_slot bs _ _ spec _ Block In0 Slot)as(r & I & E);exists r;split;[|exact E];apply in_or_app;left;apply in_or_app;auto.
- destruct(row_at_slot tx _ _ spec _ Tx In0 Slot)as(r & I & E);exists r;split;[|exact E];apply in_or_app;left;apply in_or_app;auto.
- destruct(row_at_slot msg _ _ spec _ Warm In0 Slot)as(r & I & E);exists r;split;[|exact E];apply in_or_app;auto. }
destruct Hit as(r & I & E);destruct(proj1 Gr r I)as(Ready & Away).
rewrite(reusable_address_unique s hp hp q r Row Ready(eq_sym E));exact Away.
Qed.

Lemma region_owning X:runtime_tables_owning s bs tx msg fence first X ->runtime_tables_owning t bs tx msg fence first X.
Proof.
intros Own.
destruct Own as(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(w2n_lt hp)as Small;pose proof after_frontier as Front.
assert(Keep:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a [B|[T|[Msg|(r & b & k & I & Seg & Cell)]]].
- apply Write;[| |apply outside_low];unfold contained_word in *;lia.
- apply Write;[| |apply outside_high];unfold contained_word in *;lia.
- apply Write;[| |apply outside_high];unfold contained_word in *;lia.
- destruct(proj1 Gr r I)as(Ready & _).
enough(Good:apart_from O r)by exact(row_words r Ready Good b k a Seg Cell).
apply in_app_or in I as[I|I];[apply in_app_or in I as[I|I]|].
+ destruct(slot_row bs _ _ r Block I)as(spec & Is & Slot);exact(slot_apart bs _ r spec(or_introl eq_refl)Is Slot Ready).
+ destruct(slot_row tx _ _ r Tx I)as(spec & Is & Slot);exact(slot_apart tx _ r spec(or_intror(or_introl eq_refl))Is Slot Ready).
+ destruct(slot_row msg _ _ r Warm I)as(spec & Is & Slot);exact(slot_apart msg _ r spec(or_intror(or_intror eq_refl))Is Slot Ready). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Names by(cbn;tauto);exact Bs|split;[rewrite Names by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len Q;specialize(Bounds b len Q);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.

Theorem region_packet:Pk t.
Proof.
pose proof(region_owning O(proj1(proj2 P)))as OwnT;pose proof after_frontier as Front.
pose proof P as((RM & Ix & Fl & Lk) & Own & Nm & Live & Place).
pose proof Layout as(_ & _ & _ & _ & _ & Sponge & Gaps & Sub).
pose proof Own as(h & old & fresh & warm & H & _ & _ & BsTx & TxFence & FenceMsg & MsgFirst & FirstHp & _).
pose proof(heap_fold s hp h Ptr H)as E;subst h;clear H.
pose proof(w2n_lt hp)as Small.
assert(Base:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->O b len)
by(intros b len I;exact(Sub b len(or_introl I))).
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply Write;[| |apply outside_high];rewrite frame_slot_offset by lia;lia. }
refine(packet_advance_after s t P _ OwnT
(fun k I=>Names k(or_intror(or_intror I)))Dom Byte _ _ _).
- split;[exact(runtime_table_restriction t bs tx msg fence first O _ Base OwnT)|split;[|split]].
+ refine(read_indexes_transfer s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop RM Ix Ptr Stop(proj1 Span)Dom Byte
(Cells 8 ltac:(lia))_ _).
* unfold gas_cell;apply Write;[| |apply outside_low];rewrite frame_slot_offset by lia;lia.
* intros base off q Which Slot Row _ b len a Seg Cell.
enough(Good:apart_from O q)by exact(row_words q(proj1 Row)Good b len a Seg Cell).
destruct Which as[(-> & ->)|(-> & ->)].
-- exact(slot_apart bs _ q account_index_table(or_introl eq_refl)ltac:(apply in_or_app;right;left;reflexivity)(proj2 Slot)(proj1 Row)).
-- exact(slot_apart tx _ q(Build_record_table 8 20 24 32)(or_intror(or_introl eq_refl))ltac:(left;reflexivity)(proj2 Slot)(proj1 Row)).
+ apply(transaction_field_floor_frame s t tx Fl);intros spec I.
apply Cells;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate.
+ intros spec I;destruct(Lk spec I)as(h & row & H & Slot & Row).
pose proof(heap_fold s hp h Ptr H)as E;subst h.
exists stop,row;split;[exact Stop|split;[rewrite Cells by(clear -I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate);exact Slot|]].
apply(widen_truncate_row t hp stop row(proj1 Span)).
apply(truncate_row_segments s t hp row Row Dom Byte).
pose proof(slot_apart tx _ row spec(or_intror(or_introl eq_refl))I Slot(proj1 Row))as Good.
exact(row_words row(proj1 Row)Good).
- intros q Hq;pose proof(heap_fold s hp q Ptr Hq)as E;subst q;exists stop;exact(conj Stop(proj1 Span)).
- intros a L U;apply Write;[lia|lia|apply outside_low;lia].
- intros c k a Seg Hi Cell;pose proof(proj1(proj2(proj2 Layout)));apply Write.
+ destruct Layout as(_ & _ & A1 & _ & A2 & _);unfold contained_word in Cell;lia.
+ destruct Own as(h' & _ & _ & _ & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(heap_fold s hp h' Ptr H')as E;subst h'.
destruct(Fit c k(Sub c k(or_intror(or_intror Seg))))as(_ & _ & End);unfold contained_word in Cell;lia.
+ intros b len I;destruct(Free b len I)as(_ & _ & _ & Away);specialize(Away c k Seg Hi).
unfold segment_apart in Away;unfold contained_word in Cell;lia.
Qed.
Lemma region_key k:packet_key bs tx msg fence first s k ->packet_key bs tx msg fence first t k.
Proof. intros [Low|(Al3 & X & Own & I)];[now left|right;exact(conj Al3(ex_intro _ X(conj(region_owning X Own)I)))]. Qed.
End Step.
End Region.
End Q9n.

Module Q3N.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).


Import QnS.


Import QpL.

Import QcX.



Import Qat QU.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv.
Import Qkm Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Import Qg7 Qau QeC.
Import Qda Qgb Qj5.
Import QaM.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Import QlO Qmm QhJ.
Import QmI.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qbc Qiu Qkt QG Qak Qav.


Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import Qah QcB.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import QgV QdF.
Import Qfh Qc9 Qlx.
Import Qce QcK QhL Qfo.
Local Opaque evaluate guest_table.
 
Definition aligned_floor low (value:option(panSem.v 64)):=exists hp,value=Some(ValWord hp) /\low<=w2n hp<=w2n heap_limit /\aligned 3 hp.
Lemma release_aligned_floor {F} low (s t:state 64 F) w v:has_word s(strlit "m")w ->
low<=w2n w<=w2n heap_limit /\aligned 3 w ->evaluate(function_body guestFn_heap_release,s)=(Some(panSem.Return v),t) ->pointer_property(aligned_floor low) t.
Proof.
intros W B R;unfold function_body in R;cbn [guestFn_heap_release body] in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
rewrite (evaluate_eqn (Assign _ _ _)) in R;cbn [evaluate_body eval lookup_kvar] in R;unfold has_word in W;rewrite W in R.
destruct(is_valid_value _ _ _ _) in R;[|discriminate R];rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R.
destruct(_<=?_) in R;[injection R as _ <-|discriminate R].
exists w;split;[cbn [globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma exception_aligned_floor {F} low (s t:state 64 F) f ps p rt tag v:
List.In f heap_writers ->FLOOKUP guest_table f=Some(ps,(p,rt)) ->code s=guest_table ->pointer_property(aligned_floor low) s ->
evaluate(p,s)=(Some(Exception tag v),t) ->pointer_property(aligned_floor low) t.
Proof.
intros In Decl C (hp & Ptr & Range) E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f arena_functions) by(cbv [heap_writers arena_functions List.map List.In] in *;tauto).
apply forallb_forall with(x:=f) in T;[|exact Member];unfold exception_fields in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr") in T;[|left;reflexivity].
exists hp;split;[rewrite(before_exception_sound _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Lemma writer_aligned_floor {F} low lower f args b ls sh (s:state 64 F):
List.In f heap_writers ->f<>strlit "mem_init" ->lookup_code guest_table f args=Some(b,(ls,sh)) ->code s=guest_table ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->low<=w2n w<=w2n heap_limit /\aligned 3 w) ->
pointer_post(aligned_floor low) lower b(set_locals ls s).
Proof.
intros In Init Lookup C Marks r t E Ok Threshold Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(writer_exit_sound body false (writer_exits f ps body rt In D) _ _ _ E) as Exits.
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- cbn [heap_writers List.map List.In] in In;destruct In as [<-|[<-|[<-|[]]]];[contradiction| |].
+ assert(A:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ A Lookup) as (n & _ & Arg & ->).
destruct(heap_alloc_return (set_locals ls s) t n v C Arg E) as (hp & P & Room & Fit & _ & _ & G).
destruct Range as (w & Ptr & (Below & Upper) & _);rewrite P in Ptr;injection Ptr as ->.
exists(heap_next w n);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);split;[lia|apply aligned_align]].
+ destruct(unary_entry_value _ _ _ _ _ _ _ _ heap_release_entry Lookup) as (w & _ & W & ->).
refine(release_aligned_floor low (set_locals ls s) t w v W (Marks _ eq_refl w W) E).
pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock s) in Bound;lia.
- exact(exception_aligned_floor low (set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
Section Floor.
Context {F:Type} (root:prog 64) (start:state 64 F) (low:N).
Definition saved_aligned_from lower:=forall p s args b ls sh w,
reached root start p s ->heap_release_call p args ->lower<=clock s ->
QJ.entry_call s(strlit "heap_release")args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->low<=w2n w<=w2n heap_limit /\aligned 3 w.
Definition captured_aligned_from lower:=forall k sh tail s,
reached root start(DecCall k sh(strlit "heap_mark")[] tail)s ->lower<=clock s ->pointer_property(aligned_floor low)s.
Lemma saved_aligned_follows lower:code start=guest_table ->check_marks [] root=true ->
captured_aligned_from(lower+1) ->saved_aligned_from lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:captured_before root start(clock s)(ValWord w)).
{ destruct p;cbn [heap_release_call] in Release;try contradiction;destruct Release as [-> ->].
- eapply reached_release_argument;eassumption.
- eapply reached_bound_release_argument;eassumption. }
destruct Old as(st & k & mark_shape & tail & Earlier & Before & Ptr).
destruct(Capt _ _ _ _ Earlier ltac:(lia)) as(hp & P & Bounds).
rewrite P in Ptr;injection Ptr as ->;exact Bounds.
Qed.
Theorem all_saved_aligned:
code start=guest_table ->check_marks [] root=true ->
(forall lower,saved_aligned_from lower ->captured_aligned_from lower) ->
saved_aligned_from 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->saved_aligned_from lower).
{ induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0) as [->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(path_clock_bound _ _ _ _ Site);lia.
- apply(saved_aligned_follows lower C Check);apply Propagate.
apply(IH (fuel-1) ltac:(lia) (lower+1));lia. }
apply(R (clock start+1) 0);lia.
Qed.
Hypothesis Code:code start=guest_table.
Hypothesis NoInit:forall p s args,reached root start p s ->calls_here p(strlit "mem_init")args ->False.
Lemma reachable_aligned_writer lower (Saved:saved_aligned_from lower) p s q u:
reached root start p s ->enters_heap_writer p s q u ->pointer_post(aligned_floor low) lower q u.
Proof.
intros Site (f & args & ls & sh & In & Here & (vs & Args & L & Clock) & ->).
pose proof(path_code _ _ Code _ _ Site) as C;pose proof L as Lookup;rewrite C in Lookup.
refine(writer_aligned_floor low lower f vs q ls sh (dec_clock s) In _ Lookup C _).
- intros ->;exact(NoInit p s args Site Here).
- intros Low -> w M;refine(Saved p s args q ls sh w Site _ _ _ M).
+ destruct p;exact Here.
+ change(lower<=clock s-1) in Low;lia.
+ exists vs;auto.
Qed.
Theorem runtime_aligned_floor observer:
forallb(excluded_entry observer writer_family)(functions guestAst)=true ->
check_marks [] root=true ->writes_other_heap root=true ->pointer_property(aligned_floor low)start ->
forall p s,reached root start p s ->observer p=true ->pointer_property(aligned_floor low)s.
Proof.
intros Table Marks Pure Init.
assert(Saved:saved_aligned_from 0).
{ apply(all_saved_aligned Code Marks);intros lower Old k sh tail s Site Bound.
exact(reached_pointer_property root start lower (aligned_floor low) Code (reachable_aligned_writer lower Old)
heap_observer observer_table Init Pure _ _ Site ltac:(reflexivity) Bound). }
intros p s Site Mark;exact(reached_pointer_property root start 0 (aligned_floor low) Code
(reachable_aligned_writer 0 Saved) observer Table Init Pure p s Site Mark (N.le_0_l _)).
Qed.
End Floor.
Theorem returning_aligned_floor {F} p(s t:state 64 F) low ret:
code s=guest_table ->check_marks [] p=true ->writes_other_heap p=true ->
excludes_site mem_init_mark after_memory_init p=true ->pointer_property(aligned_floor low)s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->pointer_property(aligned_floor low)t.
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_aligned_from p s low 0).
{ apply(all_saved_aligned p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (aligned_floor low) C (reachable_aligned_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post p s 0 (aligned_floor low) C (reachable_aligned_writer p s low C NoInit 0 Saved) (p,s)(reached_root _ _) Pure _ t E Logic.I (N.le_0_l _) Init).
Qed.
Theorem resuming_aligned_floor {F} p(s t:state 64 F) low r:
code s=guest_table ->check_marks [] p=true ->writes_other_heap p=true ->
excludes_site mem_init_mark after_memory_init p=true ->pointer_property(aligned_floor low)s ->
evaluate(p,s)=(r,t) ->heap_resumes r ->pointer_property(aligned_floor low)t.
Proof.
intros C Marks Pure No Init E Resume.
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_aligned_from p s low 0).
{ apply(all_saved_aligned p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (aligned_floor low) C (reachable_aligned_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post p s 0 (aligned_floor low) C (reachable_aligned_writer p s low C NoInit 0 Saved) (p,s)(reached_root _ _) Pure _ t E Resume (N.le_0_l _) Init).
Qed.
End Q3N.

Module QaaM.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import QaI QnM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N.
Import QcK QaC Qac.
Section Carry.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variable W:word 64->N->Prop.
Hypothesis Free:free_regions O item bs arr tx msg W.
 
Definition steady (a:word 64):=(exists b len,O b len /\w2n log+journal_bytes<=w2n b /\w2n(block_key_address bs)+64<=w2n b /\contained_word b len a) /\
outside W a.
Definition carry (c u:S):=Pk u /\(forall k,Key c k ->Key u k) /\forall a,steady a ->memory u a=memory c a.

Lemma carry_start c:Pk c ->carry c c.
Proof. intro P;split;[exact P|split;[auto|reflexivity]]. Qed.
Lemma carry_data c u t:memory_globals t=memory_globals u ->memaddrs t=memaddrs u ->be t=be u ->carry c u ->carry c t.
Proof.
intros D Dm B (P & K & Sy);split;[exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first u t D Dm B P)|split].
- intros k Ck;exact(packet_key_keep bs tx log msg fence first u t k(keep_refl bs tx log msg fence first u t D Dm B)(K k Ck)).
- intros a A;rewrite <-(Sy a A);exact(f_equal(fun d=>fst d a)D).
Qed.
Lemma carry_writer c u t:carry c u ->Pk t ->keep u t ->carry c t.
Proof.
intros (P & K & Sy) Pt Kt;split;[exact Pt|split;[intros k Ck;exact(packet_key_keep bs tx log msg fence first u t k Kt(K k Ck))|]].
intros a A;pose proof(Sy a A)as E;destruct A as((b & len & I & J & Bk & Cell) & _).
rewrite(proj2(Kt O(proj1(proj2 P)))b len I(conj J Bk)a Cell);exact E.
Qed.
Lemma steady_span c u hp a:carry c u ->heap_ptr_at u hp ->steady a ->w2n bs+80<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros ((_ & Own & _) & _) H ((b & len & I & J & _ & Cell) & _).
destruct Own as(hq & _ & _ & _ & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(heap_fold u hp hq H Hq)as E;subst hq;destruct(Fit b len I)as(_ & _ & End).
pose proof(proj1(proj2(proj2 Layout)))as Lg;unfold contained_word in Cell;lia.
Qed.
Theorem carry_region c u t hp:carry c u ->heap_ptr_at u hp ->pointer_property(aligned_floor(w2n hp))t ->
(forall k,List.In k(strlit "bs"::strlit "ts"::name_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->
memaddrs t=memaddrs u ->be t=be u ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->outside W a ->memory t a=memory u a) ->carry c t.
Proof.
intros C H (stop & Stop & Span & Al) Names Dom Byte Write.
pose proof C as(P & K & Sy);split;[|split].
- exact(region_packet O ws item bs pl rows n bo arr tx log buf msg fence first Layout W Free u t hp stop P H Stop Al Span Names Dom Byte Early Write).
- intros k Ck;exact(region_key O ws item bs pl rows n bo arr tx log buf msg fence first Layout W Free u t hp stop P H Stop Al Span Names Dom Byte Early Write k(K k Ck)).
- intros a A;rewrite <-(Sy a A);destruct(steady_span c u hp a C H A)as(Lo & Hi).
apply Write;[|exact Hi|exact(proj2 A)].
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Layout))))));lia.
Qed.
Lemma carry_heap c u:carry c u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n hp<=w2n heap_limit.
Proof. intros((_ & (hp & _ & _ & _ & H & Al & Lim & _) & _) & _);exists hp;exact(conj H(conj Al Lim)). Qed.

 
Lemma carry_store c u t a e dst:carry c u ->eval u a=Some(ValWord dst) ->(exists w,eval u e=Some(ValWord w)) ->
evaluate(panLang.Store a e,u)=(None,t) ->(forall b,outside W b ->b<>dst) ->carry c t.
Proof.
intros C At (w & Val) Run Off;destruct(carry_heap c u C)as(hp & H & Al & Lim).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as G.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(carry_region c u t hp C H _ _ Dom Byte _).
- exists hp;split;[rewrite G;exact H|split;[lia|exact Al]].
- intros k _;now rewrite G.
- intros b _ _ Out;exact(proj2(proj2(stored_word u t a e dst w At Val Run))b(Off b Out)).
Qed.
End Carry.
End QaaM.

Module Qae6.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q8K Qabj Qaac.
Import QaL QaB Qme QaZ.
 
Section Spine.
Variables (K:list mlstring)(leaf cut:prog 64->bool)(effect:funname->list(exp 64)->bool).
Fixpoint spine_target(p:prog 64):option(prog 64):=if cut p then Some p else match p with
|Dec x _ _ b=>if free_name K x then spine_target b else None
|Seq a b=>if keeps K leaf effect a then spine_target b else None
|DecCall x _ f args b=>if effect f args then if free_name K x then spine_target b else None else None
|_=>None end.
Context {F:Type}(root:prog 64)(start:state 64 F)(L:state 64 F->Prop).
Hypothesis coded:code start=guest_table.
Hypothesis same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->L s ->L t.
Hypothesis leaves:forall p s t,leaf p=true ->reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Hypothesis effects:forall p u f args body ls rt v t,effect f args=true ->calls_here p f args ->
reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Theorem spine_sound p q:spine_target p=Some q ->forall s t,reached root start p s ->L s ->evaluate(p,s)=(None,t) ->
exists u z,caller_path cut q u p s /\L u /\evaluate(q,u)=(None,z) /\
memory_globals t=memory_globals z /\memaddrs t=memaddrs z /\be t=be z.
Proof.
induction p;intros Check st fin At Init Run;cbn[spine_target]in Check;
match type of Check with context[if cut ?x then _ else _]=>destruct(cut x)eqn:Stop end;
try solve[injection Check as <-;exists st,fin;split;[now apply at_mark|repeat split;auto]];try discriminate Check.
- destruct(free_name K m)eqn:Free;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval st e)as[val|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
apply bool_decide_spec in Shape.
change(set_locals _ st)with(set_var m val st)in Run.
destruct(evaluate(p,_))as[res w]eqn:B;injection Run as -> <-.
destruct(IHp Check(set_var m val st)w)as(u & z & Path & Lu & Ev & D);
[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact(set_var_keeps K L same m val st Free Init)|exact B|].
exists u,z;split;[eapply after_dec;eauto|split;[exact Lu|split;[exact Ev|exact D]]].
- destruct(keeps K leaf effect p1)eqn:Keep;[|discriminate Check].
destruct(seq_done _ _ _ _ Run)as(mid & A & B).
assert(Lm:L mid).
{ refine(keeps_sound K leaf effect root start L _ _ _ p1 Keep st mid _ Init A);first[eassumption|eapply reached_child;[exact At|apply seq_left_run]]. }
destruct(IHp2 Check mid fin)as(u & z & Path & Lu & Ev & D);[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ A)]|exact Lm|exact B|].
exists u,z;split;[eapply after_seq;eauto|auto].
- destruct(effect m0 l)eqn:Eff;[|discriminate Check];destruct(free_name K m)eqn:Free;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];
destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run].
destruct res;try discriminate Run;destruct(_ && _)%bool eqn:Shapes;[|discriminate Run].
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call st m0 l body ls rt)as Enter.
apply andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2.
destruct(evaluate(p,_))as[res w]eqn:C;injection Run as -> <-.
destruct(IHp Check _ w(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter B S1 S2))
(set_var_keeps K L same m v _ Free(effects(DecCall m s m0 l p)st m0 l body ls rt v u Eff(conj eq_refl eq_refl)At Init Enter B)) C)as(x & z & Path & Lu & Ev & D).
exists x,z;split;[eapply after_bind;eauto|split;[exact Lu|split;[exact Ev|exact D]]].
Qed.
End Spine.
End Qae6.

Module Q8q.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qao Qbo Qan QLX Qgh QgV Qcx QbR Qga Qbq Qbc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6.
Import QcK QaC Qac QaI Qay QwP QRo QIq QJP QKq QFl QazA QRN QQo QRm.
Import QdR QbU Qaj QTH QwE QUm QNW Qqq QaL QlU Qcl.
 
Definition writer_site(p:prog 64):=match p with DecCall _ _ f args _|panLang.Call _ f args=>account_writer f args|_=>false end.
Definition late f:=outside_transaction f && negb(bool_decide(f=strlit "process_withdrawals")).
Definition receipt_rows:prog 64:=Seq raw_log_loop after_receipt_rows.
Definition fixed_names:=strlit "bo"::strlit "be"::strlit "bs"::strlit "ts"::name_keys.
Definition sender_args(args:list(exp 64)):=match args with
|[Var Local k;_]=>bool_decide(k=strlit "sender")
|[panLang.Load One(Op asm.Add[Var Global k;panLang.Const w]);_]=>bool_decide(k=strlit "be") && bool_decide(w=n2w 32)
|_=>false end.
Definition is_allocator f:=bool_decide(f=strlit "lst_new") || bool_decide(f=strlit "encode_receipt").
Definition before_effect(f:funname)(args:list(exp 64)):=
if bool_decide(f=strlit "create_ether") then sender_args args else
receipt_reader f || (receipt_division f || is_allocator f).
Definition block_offset (w:word 64):=existsb(fun c=>bool_decide(w=(n2w c:word 64)))[0;8;16;48].
Definition block_leaf(p:prog 64):=match p with
|panLang.Store(Op asm.Add[Var Global k;panLang.Const w])(Op _ _)=>bool_decide(k=strlit "bo") && block_offset w|_=>false end.
Definition before_leaf p:=block_leaf p || field_store_mark p.
Definition credit_cut(p:prog 64):=match p with
|panLang.Call(Some(None,None))f args=>bool_decide(f=strlit "create_ether") && sender_args args|_=>false end.
Definition before_cut p:=raw_loop_parent p || credit_cut p.
Definition before_locals:=[strlit "sender";strlit "index";strlit "out"].
Example before_checks:
forallb(excluded_entry writer_site late)(functions guestAst)=true /\
walk before_locals writer_site late before_leaf before_cut before_effect (fun _ _=>false) receipt_prefix=true /\
spine_target before_locals before_leaf raw_loop_parent before_effect receipt_prefix=Some receipt_rows /\
(forallb(excluded_entry raw_loop_parent late)(functions guestAst)=true /\
enclosing_on_spine raw_loop_parent raw_loop_parent late receipt_prefix=Some receipt_rows /\
excludes_site raw_loop_parent late raw_log_loop=true /\excludes_site raw_loop_parent late after_receipt_rows=true) /\
excludes_site writer_site late raw_log_loop=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma rows_only (s u:S)q:code s=guest_table ->reached receipt_prefix s q u ->raw_loop_parent q=true ->q=receipt_rows.
Proof.
intros C At Mark;destruct before_checks as(_ & _ & _ & (Closed & Where & A & B) & _).
destruct(enclosing_on_spine_sound raw_loop_parent raw_loop_parent late Closed _ _ Where s u q C At Mark)as(v & Path & Inside).
pose proof(path_code _ _ C _ _(cut_path_reaches _ _ _ _ _ Path))as Cv.
destruct(reach_first _ _ _ _ Inside)as[(E & _)|(p & w & Edge & Next)];[exact(eq_sym E)|exfalso].
pose proof(child_code _ _ _ _ Cv Edge)as Cw;inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed _ _ _ _ Cw A Next);congruence.
- pose proof(excluded_reach _ _ Closed _ _ _ _ Cw B Next);congruence.
Qed.
Definition name_family f:=(after_init_name f && outside_block_callers f) && negb(existsb(fun g=>bool_decide(f=g))(List.map strlit["state_fresh_tx";"process_transaction";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"process_withdrawals"])).
Example before_names:forallb(fun k=>forallb(Qah.entry_ok k name_family)(functions guestAst) &&
keeps_key k name_family receipt_prefix && keeps_key k name_family(function_body guestFn_lst_new) &&
keeps_key k name_family(function_body guestFn_encode_receipt))fixed_names=true.
Proof. vm_compute;reflexivity. Qed.
Example before_allocators:forallb(fun p=>check_marks [] p && writes_other_heap p && excludes_site mem_init_mark after_memory_init p)
[function_body guestFn_lst_new;function_body guestFn_encode_receipt]=true.
Proof. vm_compute;reflexivity. Qed.
Example division_names:forallb(fun k=>forallb(Qah.entry_ok k division_routines)(functions guestAst))(strlit "heap_ptr"::fixed_names)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fixed_name (p q:prog 64)(s t:S) r k:List.In k fixed_names ->code s=guest_table ->
List.In p[receipt_prefix;function_body guestFn_lst_new;function_body guestFn_encode_receipt] ->
(reached p s q t \/evaluate(p,s)=(r,t)) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C Which Run;pose proof before_names as All;rewrite List.forallb_forall in All.
pose proof(All k I)as A;repeat rewrite andb_true_iff in A;destruct A as(((Closed & A) & B) & E).
assert(Safe:keeps_key k name_family p=true)by(destruct Which as[<-|[<-|[<-|[]]]];assumption).
destruct Run as[At|Run];[exact(proj2(reached_keeps_key _ _ Closed p s q t C Safe At))|].
exact(run_keeps_key _ _ Closed(p,s)C Safe r t Run).
Qed.
Lemma loaded_word (u:S) e v p w:eval u(panLang.Load One e)=Some v ->eval u e=Some(ValWord p) ->memory u p=Word w ->v=ValWord w.
Proof.
intros V E M;cbn[eval]in V;rewrite E in V;cbn[ValWord mem_load mem_load_f is_wf_shape]in V.
destruct(classical_dec _)in V;[rewrite M in V;injection V as <-;reflexivity|discriminate V].
Qed.
Lemma op_word (u:S) o es v:eval u(Op o es)=Some v ->exists w,v=ValWord w.
Proof.
intro V;cbn[eval]in V;destruct(extra.OPT_MMAP _ _)as[vs|]in V;[|discriminate V].
destruct(list.EVERY _ _)in V;[|discriminate V];destruct(wordLang.word_op _ _)as[w|]in V;[|discriminate V].
injection V as <-;exists w;reflexivity.
Qed.

Section Before.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Variables (be0 rcs skey fee:word 64)(j:N).
 
Definition before_writes (b:word 64)(len:N):=len=8 /\
((exists c,List.In c[0;8;16;48] /\b=(bo+n2w c)%w) \/exists h:bool,b=(rcs+n2w(16*j+(if h then 8 else 0)))%w).
Local Abbreviation Steady:=(steady O bs log before_writes).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first before_writes caller).
Definition before_facts:=
FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals caller)(strlit "be")=Some(ValWord be0) /\
(has_word caller(strlit "sender")skey /\Key caller skey) /\has_word caller(strlit "index")(n2w j) /\
(gas_cell caller bo 32=Word rcs /\Steady(bo+n2w 32)%w) /\
(gas_cell caller be0 32=Word fee /\Steady(be0+n2w 32)%w /\Key caller fee).
Hypothesis Free:free_regions O item bs arr tx msg before_writes.
Hypothesis Facts:before_facts.
Definition before_inv (u:S):=Carry u /\forall k,List.In k before_locals ->FLOOKUP(locals u)k=FLOOKUP(locals caller)k.
Lemma caller_mapped:mapped caller.
Proof. exact(path_mapped _ _ _ _ M0 Root). Qed.
Lemma before_path p u:reached receipt_prefix caller p u ->mapped u /\
forall k,List.In k fixed_names ->FLOOKUP(globals u)k=FLOOKUP(globals caller)k.
Proof.
intro At;split;[exact(path_mapped _ _ _ _ caller_mapped At)|intros k I].
exact(fixed_name receipt_prefix p caller u None k I(proj1 caller_mapped)(or_introl eq_refl)(or_introl At)).
Qed.
 
Lemma sender_operand p u f args b ls rt:bool_decide(f=strlit "create_ether")=true ->sender_args args=true ->reached receipt_prefix caller p u ->
before_inv u ->QJ.entry_call u f args b ls rt ->
Pk u /\exists key,Key u key /\has_word(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Name Good At ((P & K & Sy) & Loc) Enter;split;[exact P|].
apply bool_decide_spec in Name;subst f.
destruct(before_path p u At)as(M & Names).
destruct Facts as(Bo & Be & (Sn & Ks) & _ & _ & (Fc & Fs & Kf)).
pose proof Enter as(vs & Args & _ & _).
assert(Addr:exists key v2,Key u key /\vs=[ValWord key;v2]).
{ destruct args as[|e[|e2[|]]];try(exfalso;cbn in Good;repeat match type of Good with context[match ?x with _=>_ end]=>destruct x end;discriminate Good).
cbn[extra.OPT_MMAP]in Args;destruct(eval u e)as[v1|]eqn:E1;[|discriminate Args];destruct(eval u e2)as[v2|];[|discriminate Args].
injection Args as <-.
assert(V:v1=ValWord skey \/v1=ValWord fee).
{ unfold sender_args in Good;repeat match type of Good with context[match ?x with _=>_ end]=>destruct x;try discriminate Good end.
- apply bool_decide_spec in Good;subst;left.
cbn[eval lookup_kvar]in E1;unfold has_word in Sn;rewrite Loc,Sn in E1 by(cbn;tauto);injection E1 as <-;reflexivity.
- right;apply andb_true_iff in Good as(G1 & G2);apply bool_decide_spec in G1,G2;subst.
refine(loaded_word u _ v1(be0+n2w 32)%w fee E1(gas_address_eval u(strlit "be")be0 32 _)_).
+ rewrite Names by(cbn;tauto);exact Be.
+ rewrite(Sy _ Fs);exact Fc. }
destruct V as[->| ->];eexists _,v2;(split;[|reflexivity]);apply K;assumption. }
destruct Addr as(key & v2 & Kk & ->);exists key;split;[exact Kk|].
destruct(entry_locals u _ _ b ls rt _ _ _ _(proj1 M)(proj1(proj2 credit_decls))Enter Args)as(_ & ->).
unfold has_word;change(FLOOKUP(FEMPTY|+(strlit "addr",ValWord key)|+(strlit "amount",v2))(strlit "addr")=Some(ValWord key)).
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma before_same (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k before_locals ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->before_inv s ->before_inv t.
Proof.
intros D Dm B Lo (C & L);split;[|intros k I;rewrite Lo by exact I;exact(L k I)].
exact(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first before_writes caller s t D Dm B C).
Qed.
Lemma before_store a e s t:before_leaf(panLang.Store a e)=true ->reached receipt_prefix caller(panLang.Store a e)s ->before_inv s ->
evaluate(panLang.Store a e,s)=(None,t) ->exists dst w,eval s a=Some(ValWord dst) /\eval s e=Some(ValWord w) /\before_writes dst 8.
Proof.
intros Leaf At (C & L) Run;destruct(before_path _ s At)as(M & Names).
destruct Facts as(Bo & _ & _ & Ix & (Rc & Rs) & _).
pose proof(eq_trans(Names _ ltac:(left;reflexivity))Bo)as Bu.
destruct(eval s a)as[va|]eqn:Ea.
2:{ exfalso;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ea in Run;discriminate Run. }
assert(Wa:exists dst,va=ValWord dst).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ea in Run.
repeat match type of Run with context[match ?x with _=>_ end]=>destruct x;try discriminate Run end;eexists;reflexivity. }
destruct Wa as(dst & ->);destruct(stored_value _ _ _ _ Run)as(v & Ev).
apply orb_true_iff in Leaf as[Leaf|Leaf].
- unfold block_leaf in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x;try discriminate Leaf end.
apply andb_true_iff in Leaf as(G1 & G2);apply bool_decide_spec in G1;subst.
unfold block_offset in G2;apply existsb_exists in G2 as(c & Ic & G2);apply bool_decide_spec in G2;subst.
destruct(op_word s _ _ v Ev)as(w & ->);exists dst,w;split;[reflexivity|split;[exact Ev|split;[reflexivity|left;exists c;split;[exact Ic|]]]].
pose proof(eq_trans(eq_sym Ea)(gas_address_eval s(strlit "bo")bo c Bu))as X;injection X as X;exact X.
- destruct(field_site_shape caller s a e(proj1 caller_mapped)At Leaf)as(h & -> & ->).
assert(Member:List.In(receipt_field_address h,receipt_field_source h)remaining_receipt_stores)
by(destruct h;unfold receipt_field_source;cbn[remaining_receipt_stores List.In];auto).
destruct(remaining_receipt_store_shape caller s _ _ v(proj1 caller_mapped)At Member Ev)as(w & ->).
exists dst,w;split;[reflexivity|split;[exact Ev|split;[reflexivity|right;exists h]]].
assert(Is:has_word s(strlit "index")(n2w j))by(unfold has_word;rewrite L by(cbn;tauto);exact Ix).
destruct(receipt_field_value h s j dst Is Ea)as(bo' & rcs' & Bo' & Cell & ->).
rewrite Bu in Bo';injection Bo' as <-.
unfold gas_cell in Cell,Rc;rewrite(proj2(proj2 C)_ Rs),Rc in Cell;injection Cell as <-;reflexivity.
Qed.
Lemma before_leaves p s t:before_leaf p=true ->reached receipt_prefix caller p s ->before_inv s ->evaluate(p,s)=(None,t) ->before_inv t.
Proof.
intros Leaf At (C & L) Run.
assert(Shape:exists a e,p=panLang.Store a e)by(destruct p;try discriminate Leaf;do 2 eexists;reflexivity);destruct Shape as(a & e & ->).
destruct(before_store a e s t Leaf At(conj C L)Run)as(dst & w & Ea & Ev & Reg);split.
- refine(carry_store O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early before_writes Free caller s t a e dst C Ea(ex_intro _ w Ev)Run _).
intros b Out ->;specialize(Out dst 8 Reg);lia.
- intros k I;rewrite(proj1(store_keeps_bindings _ _ _ _ Run));exact(L k I).
Qed.

 
Lemma quiet_call (u en t:S) hp:before_inv u ->memory_globals en=memory_globals u ->memaddrs en=memaddrs u ->be en=be u ->
heap_ptr_at u hp ->pointer_property(aligned_floor(w2n hp))t ->
(forall k,List.In k(strlit "bs"::strlit "ts"::name_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->
memaddrs t=memaddrs en ->be t=be en ->(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a) ->
before_inv(set_locals(locals u)t).
Proof.
intros (C & L) D Dm B H Top Names Dt Bt Mem;split;[|exact L].
injection D as Dmem Dglob.
refine(carry_region O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early before_writes Free caller u(set_locals(locals u)t)hp C H Top _ (eq_trans Dt Dm)(eq_trans Bt B)_).
- intros k I;change(FLOOKUP(globals t)k=FLOOKUP(globals u)k);rewrite Names by exact I;now rewrite Dglob.
- intros a Lo Hi _;change(memory t a=memory u a);rewrite Mem by assumption;now rewrite Dmem.
Qed.
Lemma before_effects p u f args b ls rt v t:before_effect f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->before_inv u ->QJ.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->before_inv(set_locals(locals u)t).
Proof.
intros Good Here At Inv Enter Run;destruct(before_path p u At)as(M & Names);unfold before_effect in Good.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
destruct(carry_heap O ws item bs pl rows n bo arr tx log buf msg fence first before_writes caller u(proj1 Inv))as(hp & H & Al & Lim).
destruct(bool_decide(f=strlit "create_ether"))eqn:Create.
- destruct(sender_operand p u f args b ls rt Create Good At Inv Enter)as(P & key & K & A).
assert(Writer:account_writer f args=true)by(unfold account_writer;rewrite Create;reflexivity).
destruct(writer_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query p u f args b ls rt
Writer Here At Enter P key K A v t Run)as(_ & Pt & Kt).
pose proof(entry_keep bs tx log msg fence first u t ls Kt)as Ku.
split;[|exact(proj2 Inv)].
exact(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first before_writes caller t(set_locals(locals u)t)eq_refl eq_refl eq_refl
(carry_writer O ws item bs pl rows n bo arr tx log buf msg fence first before_writes caller u t(proj1 Inv)Pt Ku)).
- destruct(receipt_reader f)eqn:Reader.
{ destruct Enter as(vs & A & Look & Tick);rewrite(proj1 M)in Look.
pose proof(receipt_read_env f Reader vs b ls rt Look(set_locals ls(dec_clock u))t _(proj1 M)Run)as Data.
exact(before_same u(set_locals(locals u)t)Data Dt Bt(fun _ _=>eq_refl)Inv). }
destruct(receipt_division f)eqn:Div.
{ unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ (proj1 M) Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock u))in *.
assert(Mem:forall a,memory t a=memory u a).
{ intros a;refine(run_memory_cell b en a (proj1 M) _ (b,en)(reached_root _ _)(checked_callee u _ _ _ _ _ (proj1 M) Enter) _ t Run).
split;intros;exfalso;match goal with R:reached b en ?q ?st |- _=>
pose proof(excluded_reach _ _ division_has_no_guest_stores b en q st (proj1 M) Ex R)as Bad;discriminate Bad end. }
assert(Keys:forall k,List.In k(strlit "heap_ptr"::fixed_names) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k InK;pose proof division_names as G;rewrite List.forallb_forall in G;pose proof(G k InK)as Closed.
exact(run_keeps_key k division_routines Closed (b,en)(proj1 M)(allowed_callee k division_routines Closed u _ _ _ _ _ (proj1 M) Enter eq_refl) _ t Run). }
refine(quiet_call u en t hp Inv eq_refl eq_refl eq_refl H _ _ Dt Bt _).
- exists hp;split;[rewrite Keys by(left;reflexivity);exact H|split;[lia|exact Al]].
- intros k I;apply Keys;right;right;right;exact I.
- intros a _ _;exact(Mem a). }
assert(Which:b=function_body guestFn_lst_new /\f=strlit "lst_new" \/b=function_body guestFn_encode_receipt /\f=strlit "encode_receipt").
{ change(is_allocator f=true)in Good;unfold is_allocator in Good;apply orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f;[left|right];(split;[|reflexivity]).
- assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);exact(mapped_body u _ _ _ _ _ _ _ _(proj1 M)Fn Look).
- assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);exact(mapped_body u _ _ _ _ _ _ _ _(proj1 M)Fn Look). }
set(en:=set_locals ls(dec_clock u))in *.
assert(Top:pointer_property(aligned_floor(w2n hp))t).
{ assert(Safe:(check_marks [] b && writes_other_heap b && excludes_site mem_init_mark after_memory_init b)%bool=true).
{ pose proof before_allocators as X;rewrite List.forallb_forall in X;apply X;destruct Which as[(-> & _)|(-> & _)];cbn;auto. }
repeat rewrite andb_true_iff in Safe;destruct Safe as((A1 & A2) & A3).
refine(returning_aligned_floor b en t(w2n hp)_ (proj1 M)A1 A2 A3 _ Run).
exists hp;split;[exact H|split;[lia|exact Al]]. }
refine(quiet_call u en t hp Inv eq_refl eq_refl eq_refl H Top _ Dt Bt _).
+ intros k I;refine(fixed_name b b en t _ k(or_intror(or_intror I))(proj1 M)_(or_intror Run));destruct Which as[(-> & _)|(-> & _)];cbn;auto.
+ intros a Lo Hi;destruct Which as[(-> & ->)|(-> & ->)].
* exact(fresh_list_keeps_cell en t hp _ a M H Lim Hi Run).
* refine(encoded_receipt_frame en t hp _ _ _ _ M H Lim _ Run a Lo Hi).
refine(encoder_entry_layout caller caller_mapped en _ Scratch).
eapply reached_child;[exact At|];destruct p;cbn[Qan.calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter].
Qed.

 
Definition writer_ok (q:prog 64)(u:S):=Pk u /\forall f args b ls rt,account_writer f args=true ->calls_here q f args ->
QJ.entry_call u f args b ls rt ->exists key,Key u key /\has_word(set_locals ls(dec_clock u))(strlit "addr")key.
Lemma before_start:Pk caller ->before_inv caller.
Proof. intro P;split;[exact(carry_start O ws item bs pl rows n bo arr tx log buf msg fence first before_writes caller P)|reflexivity]. Qed.
Theorem before_exit cut:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
exists z t,caller_path raw_loop_parent receipt_rows z receipt_prefix caller /\before_inv z /\evaluate(receipt_rows,z)=(None,t) /\
memory_globals cut=memory_globals t /\memaddrs cut=memaddrs t /\be cut=be t.
Proof.
intros P Run.
exact(spine_sound before_locals before_leaf raw_loop_parent before_effect receipt_prefix caller before_inv
before_same before_leaves before_effects receipt_prefix receipt_rows(proj1(proj2(proj2 before_checks)))caller cut(reached_root _ _)(before_start P)Run).
Qed.
Theorem before_sites cut:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
(forall z,reached receipt_prefix caller receipt_rows z ->before_inv z ->~stopped(fst(evaluate(receipt_rows,z))) ->
forall q u,reached receipt_rows z q u ->writer_site q=true ->writer_ok q u) ->
forall q u,reached receipt_prefix caller q u ->writer_site q=true ->writer_ok q u.
Proof.
intros P Run Rows q u.
destruct before_checks as(Closed & Walk & _).
refine(walk_sound before_locals writer_site late before_leaf before_cut before_effect(fun _ _=>false)receipt_prefix caller before_inv writer_ok(proj1 caller_mapped)Closed
before_same before_leaves before_effects _ _ receipt_prefix Walk caller q u(reached_root _ _)(none_unstopped _ _ _ Run)(before_start P)).
- intros p u0 f args b ls rt v z Bad;discriminate Bad.
- intros p s Cut At Calm Inv q0 t0 In0 Mark;unfold before_cut in Cut;apply orb_true_iff in Cut as[Cut|Cut].
+ pose proof(rows_only caller s p(proj1 caller_mapped)At Cut)as ->;exact(Rows s At Inv Calm q0 t0 In0 Mark).
+ destruct(before_path p s At)as(M & _).
assert(Shape:exists k f0 args0,p=panLang.Call k f0 args0)by(destruct p;try discriminate Cut;do 3 eexists;reflexivity).
destruct Shape as(k & f0 & args0 & ->).
destruct k as[[[?|][?|]]|];try discriminate Cut;cbn[credit_cut]in Cut;apply andb_true_iff in Cut as(Name0 & Good).
assert(Here:q0=panLang.Call(Some(None,None))f0 args0 /\t0=s).
{ destruct(reach_first _ _ _ _ In0)as[(E & F)|(x & w & Edge & Next)];[auto|exfalso].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body writer_site late Closed _ _ _ _ _ _(proj1 M)E ltac:(apply bool_decide_spec in Name0;subst f0;vm_compute;reflexivity))as Quiet end.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M:code(set_locals _(dec_clock s))=guest_table)Quiet Next);congruence. }
destruct Here as(-> & ->);split;[exact(proj1(proj1 Inv))|].
intros f args b ls rt Name [-> ->] Enter.
exact(proj2(sender_operand _ s f args b ls rt Name0 Good At Inv Enter)).
Qed.
End Before.
End Q8q.

Module QaoL.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qf3 Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj.
Import Qg4 Qdb Qay Qbc Qbp Qmw Qn7 QUH QbbM Qbk Qae Qt5 QbCn QYl Qhv Qav QcZ Qi4 Qdq.
Local Abbreviation get_account:=(function_body guestFn_get_account).
Local Abbreviation create:=(function_body guestFn_create_ether).
Local Abbreviation clear_account:=(function_body guestFn_clear_account_preserving_balance).
Local Abbreviation copy_body:=(function_body guestFn_acct_copy).

Import Q3C.
 
Definition held_word (c:S)(a:word 64):=w2n heap_limit<=w2n a /\exists sp,FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n a.
Definition held (c u:S):=FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals c)(strlit "scratch_ptr") /\
forall a,held_word c a ->memory u a=memory c a.
Lemma held_refl c:held c c.
Proof. split;reflexivity. Qed.
Lemma held_word_same c u a:held c u ->held_word c a ->held_word u a.
Proof. intros(E & _)(Hi & sp & P & L);split;[exact Hi|exists sp;split;[rewrite E;exact P|exact L]]. Qed.
Lemma held_trans c u t:held c u ->held u t ->held c t.
Proof.
intros A B;split;[exact(eq_trans(proj1 B)(proj1 A))|intros a L].
exact(eq_trans(proj2 B a(held_word_same c u a A L))(proj2 A a L)).
Qed.
Lemma held_data c u t:memory_globals t=memory_globals u ->held c u ->held c t.
Proof.
intros D (E & K);split;[exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)E)|].
intros a L;exact(eq_trans(f_equal(fun d=>fst d a)D)(K a L)).
Qed.
Lemma held_entry u ls t:held(set_locals ls(dec_clock u))t ->held u t.
Proof. exact(fun H=>H). Qed.

 
Definition quiet_scratch f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["acct_copy";"acct_is_empty";"alloc";"destroy_account";"destroy_storage";"htab_del";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_item";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"jdel";"jset";"memcpy";"memeq";
"modify_state_commit";"set_account";"sk_make";"trap_with";"u256_is_zero"]).
Example quiet_scratch_checks:
forallb(Qah.entry_ok(strlit "scratch_ptr")quiet_scratch)(functions guestAst)=true /\
keeps_key(strlit "scratch_ptr")quiet_scratch commit=true /\keeps_key(strlit "scratch_ptr")quiet_scratch clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma quiet_pointer (p:prog 64)(s t:S)r:keeps_key(strlit "scratch_ptr")quiet_scratch p=true ->code s=guest_table ->evaluate(p,s)=(r,t) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof. intros K C Run;exact(run_keeps_key(strlit "scratch_ptr")quiet_scratch(proj1 quiet_scratch_checks)(p,s)C K r t Run). Qed.

Import Qaf4 Q3J QaA Qat QaI Qei QbS QaAJ Q0v QaPE.
Section Held.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\keep s t.
Local Abbreviation at_prefix:=(at_prefix start caller).
Hypothesis Digest:global_word start(strlit "empty_code_hash").
 
Hypothesis Getter:forall s key ret t,at_prefix get_account s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(get_account,s)=(Some(panSem.Return ret),t) ->held s t.

Lemma commit_held (s t:S)key ret:mapped s ->Pk s ->Key s key ->has_word s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->held s t.
Proof.
intros M P K A Run;pose proof P as((RM & Ix & Fl & Lk) & _ & (J & Cap & Sk) & _);pose proof Layout as(Order & _ & L1 & L2 & _).
split;[exact(quiet_pointer commit s t _(proj1(proj2 quiet_scratch_checks))(proj1 M)Run)|intros a (Hi & _)].
assert(Kind:separated_account_commit_key tx key \/reserved_address_key s bs tx msg fence first key).
{ pose proof RM as(_ & _ & _ & _ & _ & _ & _ & BT & _).
destruct K as[[L|H]|R];[left;left;lia|left;right;exact H|now right]. }
destruct(transfer_early_commit_reserved s t bs pl rows n bo arr tx log builder msg fence first ret key M RM Ix Fl Lk Order Sk L1 L2 J Cap A Kind Run)
as(_ & _ & _ & _ & _ & High & _);exact(High a Hi).
Qed.
Lemma clear_held (s t:S)ret:mapped s ->Pk s ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->held s t.
Proof.
intros M P Run;pose proof P as((RM & Ix & Fl & Lk) & _ & (J & Cap & Sk) & _);pose proof Layout as(Order & _ & L1 & L2 & _).
split;[exact(quiet_pointer clear_storage s t _(proj2(proj2 quiet_scratch_checks))(proj1 M)Run)|intros a (Hi & _)].
destruct(returning_indexed_storage_clear_with_early s t bs pl rows n bo arr tx log builder msg fence first ret M RM Ix Fl Lk Order Sk L1 L2 J Cap Run)
as(_ & _ & _ & _ & High & _);exact(High a Hi).
Qed.

Local Abbreviation Copied:=Q3C.copied_account.
Lemma copied_data (s x t:S)hp top key:memory_globals t=memory_globals x ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "addr";strlit "a"] ->FLOOKUP(locals t)k=FLOOKUP(locals x)k) ->
Copied s hp top key x /\held s x ->Copied s hp top key t /\held s t.
Proof.
intros D Dm B Loc ((H & Names & A1 & A2) & Hx);split;[|exact(held_data s x t D Hx)].
pose proof(f_equal fst D:memory t=memory x)as Mem;pose proof(f_equal snd D:globals t=globals x)as G.
split;[|split;[rewrite G;exact Names|split;unfold has_word;rewrite Loc by(cbn;auto);assumption]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold heap_ptr_at in *;rewrite ?G,?Mem,?Dm,?B;assumption.
Qed.
 
Lemma copy_store (s x t:S)hp top key off e size:Copied s hp top key x /\held s x ->w2n hp+56<=w2n heap_limit ->off+size<=56 ->
(forall v,eval x e=Some v ->8*N.of_nat(List.length(flatten v))<=size) ->
evaluate(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w off)])e,x)=(None,t) ->Copied s hp top key t /\held s t.
Proof.
intros((H & Names & A1 & A2) & Hx) Room Span Width Run.
pose proof(w2n_lt heap_limit)as Small.
assert(Dst:w2n(hp+n2w off)%w=w2n hp+off)by(rewrite frame_slot_offset;[reflexivity|lia]).
destruct(bounded_store_effect _ e x t None(hp+n2w off)%w size(increment_eval x _ hp(n2w off)A2)ltac:(rewrite Dst;lia)Width Run)as(G & Mem).
pose proof(proj1(store_keeps_bindings _ _ _ _ Run))as Lo.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & B & _).
split;[|refine(held_trans s x t Hx _);split;[now rewrite G|intros a(Hi & _);apply Mem;unfold outside_interval;rewrite Dst;lia]].
split;[|split;[rewrite G;exact Names|unfold has_word;rewrite Lo;exact(conj A1 A2)]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold heap_ptr_at in *;rewrite ?G,?Dm,?B;try assumption.
intros y Low;rewrite <-(H9 y Low);apply Mem;unfold outside_interval;rewrite Dst;lia.
Qed.
Lemma copied_start (s u:S)key:mapped s ->Pk s ->has_word s(strlit "addr")key ->evaluate(account_copy_call,s)=(None,u) ->
exists hp top,w2n hp+56<=w2n heap_limit /\Copied s hp top key u /\held s u.
Proof.
intros M P A Run;pose proof P as((RM & _) & _);destruct RM as(hp & old & fresh & warm & Ptr & Al & Lim & _).
destruct(proj2(assigned_exit _ _ _ _ _ _ Run)eq_refl)as(b & ls & rt & v & w & Enter & Ev & Eu).
destruct(entry_shape s _ _ b ls rt _ _ _(proj1 M)Enter(proj1 credit_decls))as(-> & _).
destruct(acct_copy_range(set_locals ls(dec_clock s))w hp v M Ptr Lim Ev)as(-> & Span & G & Mem).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & B & _).
assert(Gu:globals u=globals s|+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))))by(subst u;exact G).
assert(Other:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]. }
exists hp,(heap_next hp(n2w 56));split;[lia|split;[split;[|split;[|split]]|split]].
- constructor.
+ exact Ptr.
+ unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
+ exact(aligned_heap_next hp(n2w 56)).
+ lia.
+ apply Other;discriminate.
+ apply Other;discriminate.
+ subst u;exact Dm.
+ subst u;exact B.
+ intros y Low;subst u;exact(Mem y(or_introl Low)).
- intros k I;apply Other;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I.
- subst u;unfold has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A].
- subst u;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
- apply Other;discriminate.
- intros a(Hi & _);subst u;apply(Mem a);right;lia.
Qed.
Lemma commit_end (s x z:S)hp top key v:mapped x ->Pk s ->Key s key ->Copied s hp top key x /\held s x ->
evaluate(commit_balance,x)=(Some(panSem.Return v),z) ->held s z.
Proof.
intros Mx P K((H & Names & A1 & A2) & Hx)Run.
destruct(packet_heap_keep O ws item bs pl rows n bo arr tx log buf msg fence first Layout s x hp top P H Names)as(Px & Kx).
pose proof(packet_key_keep bs tx log msg fence first s x key Kx K)as Kk.
destruct(returning_sequence(panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])
(panLang.Return(panLang.Const(n2w 0)))x z v eq_refl Run)as(y & E & Last).
destruct(plain_call_exit _ _ _ _ _ E(fun B=>B))as(_ & b & ls & rt & w1 & y1 & Enter & Evb & ->).
destruct(addr_entry x _ [Var Local(strlit "addr");Var Local(strlit "a")] b ls rt commit key _(proj1 Mx)(proj2(proj2(proj2(proj2 account_decls))))
ltac:(right;exists(strlit "a");split;[reflexivity|split;[intro E1;discriminate E1|reflexivity]])eq_refl A1 Enter)as(-> & Ae & _).
pose proof(commit_held _ y1 key w1(entry_mapped x ls Mx)(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first x ls Px)
(entry_key bs tx log msg fence first x ls key Kk)Ae Evb)as H1.
rewrite evaluate_eqn in Last;cbn[evaluate_body eval]in Last;destruct(_<=?_);[|discriminate Last];injection Last as _ <-.
exact(held_trans s x _ Hx(held_data x y1 _ eq_refl H1)).
Qed.

Example create_shape:create=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]after_account_lookup /\
after_account_lookup=Seq account_copy_call after_account_copy.
Proof. vm_compute;split;reflexivity. Qed.
Definition clear_stores:=Seq(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 0)])(panLang.Const(n2w 0)))
(Seq(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])(Var Global(strlit "empty_code_hash")))commit_balance).
Definition clear_lookup:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq account_copy_call clear_stores).
Example clear_shape:clear_account=Seq(panLang.Call(Some(None,None))(strlit "destroy_storage")[Var Local(strlit "addr")])clear_lookup.
Proof. vm_compute;reflexivity. Qed.
Definition create_tail:=after_account_copy.
Example create_tail_shape:exists args,after_account_copy=DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")args
(Seq(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 8)])(Var Local(strlit "nb")))commit_balance).
Proof. eexists;vm_compute;reflexivity. Qed.

Lemma create_tail_held (s x z:S)hp top key v:mapped x ->Pk s ->Key s key ->w2n hp+56<=w2n heap_limit ->Copied s hp top key x /\held s x ->
evaluate(after_account_copy,x)=(Some(panSem.Return v),z) ->held s z.
Proof.
intros Mx P K Room C Run;destruct create_tail_shape as(args & Shape);rewrite Shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & nb & y & w & Args & Look & Add & Rest & ->).
pose proof(return_bind_width _ _ _ _ _ x _ _ _ _ _ _ _ _ Run Args Look Add)as Wide.
rewrite(proj1 Mx)in Look.
pose proof(arithmetic_reader_sound 8(strlit "u256_add")ltac:(vm_compute;reflexivity)vs b ls rt Look _ _ _(proj1 Mx:code(set_locals ls(dec_clock x))=guest_table)Add)as D.
destruct(evaluate_invariants _ _ _ _ Add)as(Dm & _ & B & _).
set(e:=set_var(strlit "nb")nb(set_locals(locals x)y))in *.
assert(Ce:Copied s hp top key e /\held s e).
{ refine(copied_data s x e hp top key D Dm B _ C).
intros k I;unfold e;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[|reflexivity].
exfalso;subst k;cbn in I;repeat destruct I as[I|I];try discriminate I;exact I. }
assert(Me:mapped e)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)(proj1 Mx))|exact(eq_trans Dm(proj2 Mx))]).
destruct((fun G0=>returning_sequence _ _ e w v G0 Rest)eq_refl)as(m & Store & Last).
assert(Cm:Copied s hp top key m /\held s m).
{ refine(copy_store s e m hp top key 8 _ 32 Ce Room ltac:(lia)_ Store).
intros w0 Ev;unfold e in Ev;cbn[eval lookup_kvar set_var set_locals locals]in Ev;rewrite FLOOKUP_UPDATE in Ev.
destruct(decide _)as[_|N0]in Ev;[|contradiction(N0 eq_refl)];injection Ev as <-.
pose proof(length_flatten_eq_size_of_shape nb ltac:(rewrite Wide;reflexivity))as Size.
rewrite list.LENGTH_length in Size;rewrite Size,Wide;vm_compute;discriminate. }
pose proof(commit_end s m w hp top key v(mapped_preserved _ _ _ _ Store Me)P K Cm Last)as Hw.
exact(held_data s w _ eq_refl Hw).
Qed.
Lemma clear_tail_held (s x z:S)hp top key v:mapped x ->global_word x(strlit "empty_code_hash") ->Pk s ->Key s key ->w2n hp+56<=w2n heap_limit ->
Copied s hp top key x /\held s x ->evaluate(clear_stores,x)=(Some(panSem.Return v),z) ->held s z.
Proof.
intros Mx (h & Hash) P K Room C Run;unfold clear_stores in Run.
destruct((fun G0=>returning_sequence _ _ x z v G0 Run)eq_refl)as(y & One0 & Run1).
destruct((fun G0=>returning_sequence _ _ y z v G0 Run1)eq_refl)as(m & Two & Last).
assert(Cy:Copied s hp top key y /\held s y).
{ refine(copy_store s x y hp top key 0 _ 8 C Room ltac:(lia)_ One0);intros w0 Ev;injection Ev as <-;vm_compute;discriminate. }
assert(Cm:Copied s hp top key m /\held s m).
{ refine(copy_store s y m hp top key 48 _ 8 Cy Room ltac:(lia)_ Two);intros w0 Ev.
change(FLOOKUP(globals y)(strlit "empty_code_hash")=Some w0)in Ev.
rewrite(proj2(store_keeps_bindings _ _ _ _ One0)),Hash in Ev;injection Ev as <-;vm_compute;discriminate. }
exact(commit_end s m z hp top key v(mapped_preserved _ _ _ _ Two(mapped_preserved _ _ _ _ One0 Mx))P K Cm Last).
Qed.

 
Lemma lookup_then (tail:prog 64)(en z:S)key v:
at_prefix(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq account_copy_call tail))en ->
Pk en ->Key en key ->has_word en(strlit "addr")key ->
(forall s x w hp top rv,mapped x ->global_word x(strlit "empty_code_hash") ->Pk s ->Key s key ->w2n hp+56<=w2n heap_limit ->
Copied s hp top key x /\held s x ->evaluate(tail,x)=(Some(panSem.Return rv),w) ->held s w) ->
evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq account_copy_call tail),en)=(Some(panSem.Return v),z) ->held en z.
Proof.
intros At P K A Tail Run;pose proof(Q3C.prefix_mapped start caller M0 _ _ At)as M.
pose proof Run as Run0;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & a & y & w & Args & Look & Get & Rest & ->).
pose proof(return_bind_width _ _ _ _ _ en _ _ _ _ _ _ _ _ Run0 Args Look Get)as Wide.
assert(Tick:clock en<>0).
{ intro Z;rewrite evaluate_eqn in Run0;cbn[evaluate_body]in Run0;rewrite Args,Look,Z in Run0;discriminate Run0. }
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call en(strlit "get_account")[Var Local(strlit "addr")]b ls rt)as Enter.
destruct(addr_entry en _ [Var Local(strlit "addr")]b ls rt get_account key _(proj1 M)(proj2(proj2(proj2 lookup_decls)))
ltac:(left;split;reflexivity)eq_refl A Enter)as(-> & Ae & _).
pose proof(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first en ls P)as Pe.
pose proof(entry_key bs tx log msg fence first en ls key K)as Ke.
assert(AtG:at_prefix get_account(set_locals ls(dec_clock en))).
{ refine(Q3C.prefix_inside start caller _ _ _ _ At _);eapply reached_child;[apply reached_root|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(Getter _ key a y AtG Pe Ae Ke Get)as Hg.
destruct(get_account_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key AtG Pe Ke Ae a y Get)as(_ & Py & Ky).
set(s:=set_var(strlit "a")a(set_locals(locals en)y))in *.
assert(Ms:mapped s)by exact(mapped_preserved _ _ _ _ Get M).
assert(Ps:Pk s)by exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first y s eq_refl eq_refl eq_refl Py).
assert(Ks:Key s key).
{ refine(packet_key_keep bs tx log msg fence first en s key _ K).
exact(keep_locals bs tx log msg fence first en y _(entry_keep bs tx log msg fence first en y ls Ky)). }
assert(As:has_word s(strlit "addr")key).
{ unfold s,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A]. }
destruct((fun G0=>returning_sequence _ _ s w v G0 Rest)eq_refl)as(x & Copy & Last).
destruct(copied_start s x key Ms Ps As Copy)as(hp & top & Room & C).
assert(Dx:global_word x(strlit "empty_code_hash")).
{ pose proof(reached_global_word _ _ _ _ _(proj2 At)Digest)as G0.
refine(global_word_after _ s x _ _ _ Copy);refine(global_word_after _ _ _ _ _ _ Get);exact G0. }
pose proof(Tail s x w hp top v(mapped_preserved _ _ _ _ Copy Ms)Dx Ps Ks Room C Last)as Hw.
refine(held_trans en y _ Hg _);exact(held_data s w _ eq_refl Hw).
Qed.
Theorem create_held (en z:S)key v:at_prefix create en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->
evaluate(create,en)=(Some(panSem.Return v),z) ->held en z.
Proof.
rewrite(proj1 create_shape),(proj2 create_shape);intros At P K A Run.
exact(lookup_then after_account_copy en z key v At P K A(fun s x w hp top rv Mx _ Ps Ks Room C R=>create_tail_held s x w hp top key rv Mx Ps Ks Room C R)Run).
Qed.
Theorem clear_account_held (en z:S)key v:at_prefix clear_account en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->
evaluate(clear_account,en)=(Some(panSem.Return v),z) ->held en z.
Proof.
rewrite clear_shape;intros At P K A Run;pose proof(Q3C.prefix_mapped start caller M0 _ _ At)as M.
destruct((fun G0=>returning_sequence _ _ en z v G0 Run)eq_refl)as(u & Destroy & Rest).
destruct(plain_call_exit _ _ _ _ _ Destroy(fun B=>B))as(_ & b & ls & rt & w1 & y1 & Enter & Ev & Eu).
destruct(entry_shape en _ _ b ls rt _ _ _(proj1 M)Enter(proj1(proj2(proj2 account_decls))))as(-> & _).
pose proof(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first en ls P)as Pe.
pose proof(clear_held _ y1 w1(entry_mapped en ls M)Pe Ev)as Hd.
destruct(destroy_storage_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _(entry_mapped en ls M)Pe w1 y1 Ev)as(_ & Py & Ky).
assert(Au:at_prefix clear_lookup u)by(refine(Q3C.prefix_inside start caller _ _ _ _ At _);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Destroy)]).
assert(Pu:Pk u)by(subst u;exact(packet_locals O ws item bs pl rows n bo arr tx log buf msg fence first y1 _ Py)).
assert(Ku:Key u key).
{ refine(packet_key_keep bs tx log msg fence first en u key _ K);subst u.
exact(keep_locals bs tx log msg fence first en y1 _(entry_keep bs tx log msg fence first en y1 ls Ky)). }
assert(Hu:held en u)by(subst u;exact(held_data en y1 _ eq_refl Hd)).
refine(held_trans en u z Hu _).
exact(lookup_then clear_stores u z key v Au Pu Ku ltac:(subst u;exact A)(fun s x w hp top rv Mx G Ps Ks Room C R=>clear_tail_held s x w hp top key rv Mx G Ps Ks Room C R)Rest).
Qed.

End Held.

 
Section Lookup.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Theorem lookup_held input ctxt initial k caller (s t:S)key ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
mapped start ->global_word start(strlit "scratch_ptr") ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
at_prefix start caller get_account s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->held s t.
Proof.
intros D start M0 Ptr U Saved At P A K Run Time;pose proof(proj2 At)as Source.
destruct(reached_global_word _ _ _ _ _ Source Ptr)as(sp & Sp).
pose proof P as((RM & Ix & Fl & Lk) & _).
split.
- rewrite Sp;exact(get_account_returns_scratch s t sp ret(path_mapped _ _ _ _ M0 Source)Sp Run).
- intros a(Hi & sp0 & Sp0 & Low);rewrite Sp in Sp0;injection Sp0 as <-.
refine(readable_account_high input ctxt initial k s t ret a sp lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Source RM key _ A Sp Low Hi U Saved Run Time).
destruct(packet_key_cases bs tx msg fence first s key K)as[H|(High & Fit)].
+ right;exact(proj1(packet_key_resident O ws item bs pl rows n bo arr tx log buf msg fence first s key P H)).
+ left;left;exact(conj(proj1 Ix)(conj High Fit)).
Qed.
End Lookup.

 
Example held_word_declarations:forallb(fun key=>declared_word key false guestAst)[strlit "scratch_ptr";strlit "empty_code_hash"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem held_global_words input ctxt s0 k key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
List.In key[strlit "scratch_ptr";strlit "empty_code_hash"] ->global_word(set_clock k s0)key.
Proof.
intros D I;change(global_word s0 key);refine(install_word key guestAst _ s0 false _ D _);[discriminate|].
pose proof held_word_declarations as X;rewrite List.forallb_forall in X;exact(X key I).
Qed.
End QaoL.

Module Qbew.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qat QaB QbP Qae QaG.
Import QaiT Qqq QIX QHe Qkc Qa6 QaI QY Qad.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4.
Import QCB Qbm QbX QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ QaG.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.
Import QR3 QPD QJU Qpd QH6 Qfu QKq Qoq.
Import QQ6 QL7 Qti.
Import QRG QRW QI2 QaD Qe6.
Import QSG QaB Qme QsB.
Import QaZ QbQ.
Import QJJ QOj Qi3.

Import QJP QcR Qci Qay.

Import QTd Qag Qbq.
Import QU0 QFO QTm QRm.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

 
Definition scratch_word (a:word 64):=w2n heap_limit<=w2n a.
Lemma scratch_apart (a dst:word 64):scratch_word a ->w2n dst<w2n heap_limit ->a<>dst.
Proof. unfold scratch_word;intros H L Eq;subst a;lia. Qed.

Theorem list_keeps_scratch {F}(s t:state 64 F)hp rv a:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
scratch_word a ->memory t a=memory s a.
Proof.
intros C Heap Limit Run High.
rewrite fresh_list_syntax in Run.
destruct(allocated_returning_binding _ _ _ _ _ _ _ C Run)
as(header & bytes & mid & last & Base & Room & Top1 & Mem & Code & G & Arg & Tail & ->).
unfold heap_ptr_at in Heap;rewrite Heap in Base;injection Base as <-.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes])in Arg;injection Arg as <-.
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
set(one:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)mid))in *.
destruct(allocated_returning_binding _ _ _ _ one last rv Code Tail)
as(data & size & filled & done_ & Pointer & Space & Top & Mem2 & _ & G2 & Sizes & Stores & ->).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord data))in Pointer.
rewrite G,FLOOKUP_UPDATE in Pointer;injection Pointer as <-.
set(data:=heap_next hp(n2w 24))in *.
set(two:=set_var(strlit "p")(ValWord data)(set_locals(locals one)filled))in *.
assert(Cap:exists cap,has_word s(strlit "cap")cap).
{ cbn [fresh_list_size extra.OPT_MMAP eval] in Sizes.
unfold one in Sizes;cbn [set_var set_locals locals] in Sizes;rewrite !FLOOKUP_UPDATE in Sizes.
destruct(FLOOKUP(locals s)(strlit "esz"))as[[[w]| |]|]eqn:E;
destruct(FLOOKUP(locals s)(strlit "cap"))as[[[v]| |]|]eqn:K;
try discriminate Sizes;exists v;exact K. }
destruct Cap as(cap & Cap).
assert(V:has_word two(strlit "l")hp /\has_word two(strlit "p")data /\has_word two(strlit "cap")cap).
{ unfold two,one,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(L & P & K).
change(evaluate(log_stores,two)=(Some(panSem.Return rv),done_))in Stores.
destruct(store_trace_sound two two done_ _ _ _ _ rv eq_refl (log_header_trace two hp data cap L P K) Stores)
as(_ & _ & W).
change(memory done_ a=memory s a);rewrite W.
assert(Off:forall off,off<24 ->a<>(hp+n2w off)%w).
{ intros off Lt;apply scratch_apart;[exact High|rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia]. }
cbn[written_value].
destruct(decide _)as[Eq|_];[exfalso;exact(Off 16 ltac:(lia)Eq)|].
destruct(decide _)as[Eq|_];[exfalso;exact(Off 8 ltac:(lia)Eq)|].
destruct(decide _)as[Eq|_];[exfalso;exact(Off 0 ltac:(lia)Eq)|].
change(memory filled a=memory s a);rewrite Mem2;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.

 
Theorem push_keeps_scratch {F}(s z t:state 64 F)l P key e rv value a:
mapped s ->vector_storage_frame s l P ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
scratch_word a ->memory t a=memory s a.
Proof.
intros M (hp & data & n & cap & Heap & (B & Len & K) & Pos & Size & Header & (End & Limit) & _) Run writer Val Write High.
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Protected:returning_log_slot s l scratch_word).
{ apply(log_slot_from_layout s l data hp n cap scratch_word M Heap Limit Fit Size B Len K).
- intros Spare b A[Eq|Eq];revert Eq;(apply scratch_apart;[exact A|]).
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span b A[(off & In & Eq)|(_ & Over)].
+ revert Eq;apply scratch_apart;[exact A|].
destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ unfold scratch_word in A;lia. }
destruct(Protected z rv Run)as(slot & -> & Other).
destruct(Other a High)as(Away & Before).
destruct(stored_word writer t (Var Local key)e _ value (bind_same _ _ _) Val Write)as(_ & _ & Keep).
rewrite(Keep a Away);exact Before.
Qed.

Theorem raw_log_row_scratch {F}(s t:state 64 F)bo l P a:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->evaluate(raw_log_row,s)=(None,t) ->
scratch_word a ->memory t a=memory s a.
Proof.
intros M Bo (Dom & Ptr) Live Run High.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(stored_value _ _ _ _ Store)as(v & Val).
destruct(scalar_load_word _ _ _ Val)as[w ->].
destruct(receipt_push_entry false s pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(push_keeps_scratch s z mid l P (list_slot_name false)(push_store_payload false) rv w a M Live Call Val Store High)as After.
destruct(assignment_state _ _ _ _ Step)as(value & _ & ->);exact After.
Qed.
Theorem raw_log_loop_scratch {F}(s t:state 64 F)bo l (P:footprint):
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->evaluate(raw_log_loop,s)=(None,t) ->
forall a,scratch_word a ->memory t a=memory s a.
Proof.
intros M Bo Cell Slot Live Run.
set(I:=fun u:state 64 F=>mapped u /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
leaf_table_slot u bo 40 l /\vector_storage_frame u l P /\forall a,scratch_word a ->memory u a=memory s a).
assert(Init:I s)by(exact(conj M(conj Bo(conj Slot(conj Live(fun _ _=>eq_refl)))))).
enough(Final:I t)by exact(proj2(proj2(proj2(proj2 Final)))).
refine(normal_while_invariant I _ raw_log_row eq_refl _ _ s t Init Run).
- intros u Inv;exact Inv.
- intros u z (Mu & Bu & Su & V & Old) E;destruct(raw_log_row_separated u z bo l P Mu Bu Su V E)as(New & Kept).
split;[exact(mapped_preserved _ _ _ _ E Mu)|split].
+ rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,u) (proj1 Mu) (eq_refl:keeps_key(strlit "bo")outside_block_callers raw_log_row=true) _ _ E);exact Bu.
+ split;[split|split].
* rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 Su).
* unfold gas_cell;rewrite Kept by exact Cell;exact(proj2 Su).
* exact New.
* intros a A;rewrite(raw_log_row_scratch u z bo l P a Mu Bu Su V E A);exact(Old a A).
Qed.

 
Lemma guarded_while_invariant {F}(P:state 64 F->Prop) g body:
ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) ->
(forall s t,P s ->eval s g<>Some(ValWord(n2w 0)) ->evaluate(body,dec_clock s)=(None,t) ->P t) ->
forall s t,P s -> evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Tick Step s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t Inv Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s g) as[[[w]| | ]|] eqn:G;try discriminate Run.
destruct(negb _) eqn:On in Run;[|injection Run as <-;exact Inv].
assert(Ne:eval s g<>Some(ValWord(n2w 0))).
{ rewrite G;intro Eq;injection Eq as ->;cbn in On;discriminate On. }
destruct(clock s=?0) eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s)) as[[r|]u] eqn:B in Run.
- pose proof(byte_flow_sound body Safe _ _ _ B) as Ord;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B) as C;change(clock u<=clock s-1) in C.
exact(IH(clock u) ltac:(lia) u eq_refl t (Step _ _ Inv Ne B) Run).
Qed.

 
Theorem stable_copy_loop_scratch {F}(s t:state 64 F)data n:
mapped s ->has_word s(strlit "stable_lp")data ->has_word s(strlit "i")(n2w 0) ->has_word s(strlit "nl")n ->
w2n data+8*w2n n<=w2n heap_limit ->evaluate(stable_copy_loop,s)=(None,t) ->
forall a,scratch_word a ->memory t a=memory s a.
Proof.
intros M Ptr Zero Count Fit Run.
set(I:=fun u:state 64 F=>mapped u /\(exists i,has_word u(strlit "stable_lp")data /\has_word u(strlit "i")(n2w i) /\i<=w2n n) /\
has_word u(strlit "nl")n /\forall a,scratch_word a ->memory u a=memory s a).
assert(Init:I s)by(split;[exact M|split;[exists 0;split;[exact Ptr|split;[exact Zero|lia]]|split;[exact Count|reflexivity]]]).
enough(Final:I t)by exact(proj2(proj2(proj2 Final))).
assert(Small:w2n heap_limit<dimword 64)by apply w2n_lt.
refine(guarded_while_invariant I _ stable_copy_body eq_refl (fun u H=>H) _ s t Init Run).
intros u z (Mu & (i & Pu & Iu & Le) & Nu & Old) Guard E.
assert(Lt:i<w2n n).
{ destruct(N.eq_dec i(w2n n))as[Eq|Ne];[exfalso|lia].
apply Guard;cbn[eval];rewrite Iu,Nu;cbn[ValWord word_cmp].
rewrite Eq,n2w_w2n;destruct(n<n)%w eqn:Q;[exfalso;exact(WORD_LESS_REFL n Q)|reflexivity]. }
change(I(dec_clock u))with(I u)in *;destruct(seq_done _ _ _ _ E)as(mid & Put & Step);destruct(assignment_state _ _ _ _ Step)as(v & Next & ->).
destruct(stored_value _ _ _ _ Put)as(w & Val);destruct(scalar_load_word _ _ _ Val)as[w0 ->].
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Im:has_word mid(strlit "i")(n2w i))by(unfold has_word;rewrite Loc;exact Iu).
assert(v=ValWord(n2w(i+1)))as ->.
{ pose proof(increment_eval mid(strlit "i")(n2w i)(n2w 1)Im)as Ev.
change(eval mid(increment(strlit "i")(n2w 1))=Some v)in Next;rewrite Ev in Next;injection Next as <-.
now rewrite word_add_n2w. }
split;[exact(mapped_preserved _ _ _ _ E Mu)|split;[|split]].
- exists(i+1);split;[apply bind_other;[discriminate|unfold has_word;rewrite Loc;exact Pu]|split;[apply bind_same|lia]].
- apply bind_other;[discriminate|unfold has_word;rewrite Loc;exact Nu].
- intros a A;change(memory mid a=memory s a);rewrite <-(Old a A).
refine(proj2(proj2(stored_word (dec_clock u) mid _ _ (data+n2w(i*8))%w w0 (log_index_value (dec_clock u) _ data i Pu Iu) Val Put))a _).
apply scratch_apart;[exact A|rewrite frame_slot_offset by lia;lia].
Qed.
End Qbew.

Module QbYg.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QUa.
Lemma budget_string_long {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
w2n dst+128<dimword 64 ->evaluate(string_long,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=9+w2n len /\w2n dst+k<=string_frontier dst /\ret=ValWord(n2w k) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) k.
Proof.
intros M D Len Fit E;pose proof(proj1 M) as C;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & h & mid & last & Args & Look & Header & Tail & ->).
cbn [OPT_MMAP eval] in Args;rewrite D,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_header_output_range entry mid dst len h C Base Nn ltac:(lia) Header) as (width & Small & -> & G & Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence string_copy _ bound last ret eq_refl Tail) as (u & Copy & Ret).
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:has_word bound(strlit "n")len) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:has_word bound(strlit "h")(n2w width)) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped bound) by exact(mapped_preserved _ entry _ _ Header M).
destruct(completed_string_copy bound u dst len width Mb Db Hb Nb (proj2 Small) Fit Copy) as (End & L & G' & Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn [eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(encoding_return u last _ _ _ V Ret) as (-> & ->).
exists(width+w2n len);split;[lia|split;[lia|split;[reflexivity|split;[exact(eq_trans G' G)|]]]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by (destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.


Theorem budget_bytes_output {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->w2n dst+128<dimword 64 ->
evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=9+w2n len /\w2n dst+k<=string_frontier dst /\ret=ValWord(n2w k) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) k.
Proof.
intros M D Len Fit E;eapply(byte_string_cases s t dst len ret);[exact D|exact Len| | |exact E].
- intros (R & G & Mem);exists 1;split;[lia|split;[unfold string_frontier;lia|auto]].
- intros u Cu Dom Du Nu G Mem Run;assert(Mu:mapped u) by (split;[rewrite Cu;apply M|rewrite Dom;apply M]).
destruct(budget_string_long u t dst len ret Mu Du Nu Fit Run) as (k & Lo & Hi & R & Gu & Outside).
exists k;split;[exact Lo|split;[exact Hi|split;[exact R|split;[congruence|intros a H;rewrite <-Mem;exact(Outside a H)]]]].
Qed.

Import QaDK.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.
Import QaDK QaB3.
Lemma budget_data_call {F} (s u:state 64 F) dest src size p:
mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->
evaluate(width_call(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->
exists bytes,has_word u(strlit "w")(n2w bytes) /\1<=bytes /\w2n p+bytes<=string_frontier p /\
globals u=globals s /\unchanged_around_bytes s u (w2n p) bytes /\
(exists n,eval s size=Some(ValWord n) /\bytes<=9+w2n n) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]eqn:SizeRead in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end;cbn in *;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")n)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(budget_bytes_output entry z p n val M Base Nn Fit Run)as(k & Lo & Bound & -> & G & Mem).
exists k;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact(proj1 Lo)|split;[exact Bound|split;[exact G|split;[exact Mem|split;[exists n;exact(conj SizeRead(proj2 Lo))|]]]]].
intros key K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Import QaEh Q6p Q8Y.
Lemma budget_finish_call {F}(s u:state 64 F) a b dst endp:
mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->
w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->
evaluate(width_call(strlit "rlp_finish_list")[a;b],s)=(None,u) ->
exists size,has_word u(strlit "w")(n2w size) /\1<=size /\w2n dst+size<=w2n endp /\
globals u=globals s /\unchanged_around_bytes s u (w2n dst)(w2n endp-w2n dst) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite A,B in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:has_word entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(finish_list_reserved_range entry z dst n val M D E ltac:(lia) Run)as(-> & G & Mem).
pose proof(header_width_bounds(n2w n))as Size.
exists(header_width(n2w n)+n);split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;destruct Low;[left|right];lia|]]]].
intros k K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QbYg.

Module QaoM.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import QbE QY Qhv.

 
Definition log_record_at {F}(s:state 64 F) data i:=
load_table(memory s)data(i*8).
Definition row_size_at {F}(s:state 64 F) data i:=
let row:=log_record_at s data i in
64 + w2n(load_table(memory s)row 16)*33 + w2n(load_table(memory s)row 32).
Definition row_limits {F}(s:state 64 F) data n:=
n<=4294967296 /\forall i,i<n ->let row:=log_record_at s data i in
w2n(load_table(memory s)row 16)<=1048576 /\w2n(load_table(memory s)row 32)<=1073741824.

Fixpoint row_prefix {F}(s:state 64 F) data (n:nat):N:=
match n with
| O=>16
| S i=>row_prefix s data i + row_size_at s data (N.of_nat i)
end.
Definition log_budget {F}(s:state 64 F) data (n:N):=row_prefix s data(N.to_nat n).

Lemma budget_next {F}(s:state 64 F) data i:
log_budget s data(i+1)=log_budget s data i+row_size_at s data i.
Proof.
unfold log_budget;rewrite N.add_1_r,N2Nat.inj_succ;cbn[row_prefix];now rewrite N2Nat.id.
Qed.

Lemma budget_fit {F}(s:state 64 F) data n:
row_limits s data n ->forall i,i<=n ->
log_budget s data i<=16+i*1108344896 /\log_budget s data i+400<dimword 64.
Proof.
intros(L & Rows).
assert(B:forall i,i<=n ->log_budget s data i<=16+i*1108344896).
{ intro i;induction i as[|i Step]using N.peano_ind.
- intros;change(16<=16);lia.
- intro I;rewrite <-N.add_1_r,budget_next.
specialize(Step ltac:(lia));specialize(Rows i ltac:(lia)).
unfold row_size_at;cbv zeta in *;lia. }
intros i I;specialize(B i I);split;[exact B|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QaoM.

Module QaYy.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import QbE QY Qhv.

Import QaoM QaF5 QatO Qbul QU.

Definition budget_body:=match first_loop(function_body guestFn_logs_encoded_bound)with Some(_,p)=>p|None=>Skip end.
Definition log_index:exp 64:=Op asm.Add[loc "p";Panop Mul[loc "i";panLang.Const(n2w 8)]].
Lemma budget_read {F}(s:state 64 F) data i v:
has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
eval s(panLang.Load One log_index)=Some v ->v=ValWord(log_record_at s data i).
Proof.
intros P I V;unfold log_record_at,load_table.
refine(QatO.loaded_word _ _ _ _ _ _ (QbE.loaded_word _ _) V).
change(eval s(loc "p")=Some(ValWord data))in P.
change(eval s(loc "i")=Some(ValWord(n2w i)))in I.
unfold log_index;cbn[eval extra.OPT_MMAP];rewrite P,I.
change (Some(ValWord(data+(n2w i*n2w 8+n2w 0))%w)=Some(ValWord(data+n2w(i*8))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
Qed.

Lemma budget_field {F}(s:state 64 F) row off v:
has_word s(strlit "log")row ->eval s(log_field off)=Some v ->
v=ValWord(load_table(memory s)row off).
Proof.
intros H E;unfold load_table.
exact(QatO.loaded_word _ _ _ _ _ (increment_eval s _ _ (n2w off) H)(QbE.loaded_word _ _) E).
Qed.

Definition budget_add:=Op asm.Add[loc "total";panLang.Const(n2w 64);Panop Mul[log_field 16;panLang.Const(n2w 33)];log_field 32].
Lemma budget_addition {F}(s:state 64 F) row x v:
has_word s(strlit "log")row ->has_word s(strlit "total")(n2w x) ->
eval s budget_add=Some v ->
v=ValWord(n2w(x+64+w2n(load_table(memory s)row 16)*33+w2n(load_table(memory s)row 32))).
Proof.
intros L H E.
change(eval s(loc "total")=Some(ValWord(n2w x)))in H.
assert(A:exists a b,eval s(log_field 16)=Some a /\eval s(log_field 32)=Some b).
{ unfold budget_add in E;cbn[eval extra.OPT_MMAP]in E;rewrite H in E.
destruct(eval s(log_field 16))as[[[a]| | ]|]eqn:X;try discriminate E;
destruct(eval s(log_field 32))eqn:Y;try discriminate E;eauto. }
destruct A as(a & b & X & Y).
rewrite(budget_field _ _ _ _ L X)in X;rewrite(budget_field _ _ _ _ L Y)in Y.
assert(T:eval s budget_add=Some(ValWord(n2w(x+64+w2n(load_table(memory s)row 16)*33+w2n(load_table(memory s)row 32))))).
{ apply sum_four_value;[exact H|reflexivity| |rewrite n2w_w2n;exact Y].
rewrite <-word_mul_n2w,n2w_w2n;cbn[eval extra.OPT_MMAP];rewrite X;reflexivity. }
rewrite T in E;now injection E.
Qed.

Lemma budget_step {F}(s t:state 64 F) data n i x:
has_word s(strlit "p")data ->has_word s(strlit "n")n ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "total")(n2w x) ->
evaluate(budget_body,s)=(None,t) ->
memory t=memory s /\has_word t(strlit "p")data /\has_word t(strlit "n")n /\
has_word t(strlit "i")(n2w(i+1)) /\has_word t(strlit "total")(n2w(x+row_size_at s data i)).
Proof.
intros P Nn I T E.
destruct(normal_decl _ _ _ _ _ _ E)as(v & u & Read & Run & ->).
rewrite(budget_read s data i _ P I Read)in Run.
destruct(seq_done _ _ _ _ Run)as(z & A & B).
destruct(QaF5.assigned_value _ _ _ _ A)as(y & Y & ->).
set(r:=log_record_at s data i)in *;set(a:=set_var(strlit "log")(ValWord r)s)in *.
assert(L:has_word a(strlit "log")r)by(unfold a;at_words).
assert(H:has_word a(strlit "total")(n2w x))by(unfold a;at_words).
pose proof(budget_addition a _ x y L H Y)as Ey.
subst y.
destruct(QaF5.assigned_value _ _ _ _ B)as(q & Q & ->).
lazymatch type of Q with eval ?b _=_=>set(d:=b)in * end.
assert(J:has_word d(strlit "i")(n2w i))by(unfold d,a;at_words).
change(eval d(increment(strlit "i")(n2w 1))=Some q)in Q.
rewrite(increment_eval _ _ _ _ J),word_add_n2w in Q;injection Q as <-.
unfold row_size_at;fold r;cbv zeta.
rewrite !N.add_assoc.
split;[reflexivity|].
repeat split;unfold has_word;rewrite leave_local_other by discriminate;
unfold d,a;cbn [set_var locals memory];try rewrite !FLOOKUP_UPDATE;try reflexivity;try assumption.
Qed.
End QaYy.

Module Qayj.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import QbE QY Qhv.

Import QaoM QaF5 QatO Qbul QU.

Import QaYy QnG Qg7 QfG.

Definition budget_loop:=While(Cmp asm.Less(loc "i")(loc "n"))budget_body.

Lemma budget_loop_total {F}(orig s t:state 64 F) data n i:
row_limits orig data n ->i<=n ->memory s=memory orig ->
has_word s(strlit "p")data ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "total")(n2w(log_budget orig data i)) ->
evaluate(budget_loop,s)=(None,t) ->
has_word t(strlit "total")(n2w(log_budget orig data n)).
Proof.
intros Bounds;pose proof(proj1 Bounds)as Lim.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i -> Le Mem P Nn I Tot Run.
pose proof(eval_cmp_less s(loc "i")(loc "n")(n2w i)(n2w n) I Nn)as G.
rewrite small_lt_warm in G by lia.
unfold budget_loop in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite G in Run.
destruct(N.ltb_spec i n)as[L|Ge].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(budget_body,dec_clock s))as[[r|]u]eqn:B in Run.
+ pose proof(byte_flow_sound budget_body eq_refl _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
+ pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
destruct(budget_step (dec_clock s)u data(n2w n)i(log_budget orig data i) P Nn I Tot B)
as(M & Pu & Nu & J & T).
refine(IH(clock u)ltac:(lia)u(i+1)eq_refl ltac:(lia)(eq_trans M Mem)Pu Nu J _ Run).
rewrite budget_next;unfold row_size_at,log_record_at in T|-*;change(memory(dec_clock s))with(memory s)in T;rewrite Mem in T;exact T.
- assert(i=n)by lia;subst i;injection Run as <-;exact Tot.
Qed.

Definition log_count_at {F}(s:state 64 F) logs:=w2n(load_table(memory s)logs 8).
Definition log_data_at {F}(s:state 64 F) logs:=load_table(memory s)logs 0.
Definition receipt_budget {F}(s:state 64 F) logs:=
log_budget s(log_data_at s logs)(log_count_at s logs).

Theorem logs_bound_return {F}(s t:state 64 F) logs val:
has_word s(strlit "logs")logs ->
row_limits s(log_data_at s logs)(log_count_at s logs) ->
evaluate(function_body guestFn_logs_encoded_bound,s)=(Some(panSem.Return val),t) ->
val=ValWord(n2w(receipt_budget s logs)) /\receipt_budget s logs+400<dimword 64.
Proof.
intros L Limits Run.
split;[|exact(proj2(budget_fit _ _ _ Limits _ (N.le_refl _)))].
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n & z & Nread & Run1 & ->).
pose proof(QatO.loaded_word _ _ _ _ _ (increment_eval s _ _ (n2w 8) L)(QbE.loaded_word _ _) Nread)as NE.
change(n=ValWord(load_table(memory s)logs 8))in NE;subst n.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & Pread & Run2 & ->).
lazymatch type of Pread with eval ?st _=_=>set(u:=st)in * end.
assert(Lu:has_word u(strlit "logs")logs)by(unfold u;at_words).
pose proof(QatO.loaded_word _ _ _ _ _ (increment_eval u _ _ (n2w 0) Lu)(QbE.loaded_word _ _) Pread)as PE.
change(p=ValWord(log_data_at s logs))in PE;subst p.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(total & z2 & T & Run3 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i & z3 & I & Run4 & ->).
injection T as <-;injection I as <-.
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq budget_loop(panLang.Return(loc "total")),head)=(Some(panSem.Return val),z3))in Run4.
destruct(seq_return_after budget_loop _ head z3 val (fun a b w E=>byte_flow_sound budget_loop eq_refl a b _ E) Run4)as(v & Loop & Tail).
assert(Nn:has_word head(strlit "n")(n2w(log_count_at s logs)))by(unfold log_count_at;rewrite n2w_w2n;unfold head,u;at_words).
pose proof(budget_loop_total s head v _ _ 0 Limits (N.le_0_l _) eq_refl
ltac:(unfold head;at_words) Nn ltac:(unfold head;at_words) ltac:(unfold head;at_words) Loop)as Q.
pose proof(return_value_eval _ _ _ _ Tail)as R.
change(eval v(loc "total")=Some(ValWord(n2w(receipt_budget s logs))))in Q.
rewrite R in Q;now injection Q.
Qed.
End Qayj.

Module Qcey.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import QbE QY Qhv.

Import QaoM QaF5 QatO Qbul QU.

Import QbYg QaYy Qa8.

Theorem budget_row_finish {F}(s t:state 64 F) row topics endp item len i:
mapped s ->has_word s(strlit "q")row ->has_word s(strlit "tstart")topics ->has_word s(strlit "t")endp ->
has_word s(strlit "log")item ->has_word s(strlit "i")(n2w i) ->
load_table(memory s)item 32=len ->
(w2n(item+n2w 32)%w+8<=w2n row \/w2n endp<=w2n(item+n2w 32)%w) ->
w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp+128<dimword 64 ->
evaluate(finish_log_row,s)=(None,t) ->
exists q,has_word t(strlit "q")q /\w2n row<=w2n q<=w2n endp+9+w2n len /\
globals t=globals s /\unchanged_around_bytes s t(w2n row)(w2n endp+9+w2n len-w2n row) /\
has_word t(strlit "i")(n2w(i+1)).
Proof.
intros M Q T E L I Field Apart R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(seq_done _ _ _ _ Run)as(a & Finish & Tail);destruct(seq_done _ _ _ _ Tail)as(b & Inc & Tail2).
destruct(budget_finish_call s a (loc "tstart")(loc "t") topics endp M T E R1 ltac:(lia) Finish)as(n & Wa & N & End & Ga & A & La).
assert(Ta:has_word a(strlit "tstart")topics)by(unfold has_word;rewrite La by discriminate;exact T).
pose proof(copy_width_effect "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in *.
assert(B:has_word b(strlit "r")pa)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply frame_slot_offset;lia).
assert(Qb:has_word b(strlit "q")row)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(seq_done _ _ _ _ Tail2)as(c & Data & Tail3);destruct(seq_done _ _ _ _ Tail3)as(d & Inc2 & Tail4).
assert(Ma:mapped a)by exact(mapped_preserved _ _ _ _ Finish M).
destruct(budget_data_call b c (loc "r")(log_field 24)(log_field 32) pa Ma B ltac:(lia) Data)as(k & Wc & K & Bound & Gc & C & (count & Read & Limit) & Lc).
assert(Lb:has_word b(strlit "log")item)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact L).
pose proof(budget_field b item 32 _ Lb Read)as Len.
unfold load_table in Len,Field;change(memory b)with(memory a)in Len.
rewrite A in Len by(destruct Apart;[left|right];lia).
rewrite Field in Len;injection Len as ->.
unfold string_frontier in Bound.
unfold string_frontier in Bound.
assert(Rc:has_word c(strlit "r")pa)by(unfold has_word;rewrite Lc by discriminate;exact B).
pose proof(copy_width_effect "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in *.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply frame_slot_offset;lia).
assert(Rd:has_word d(strlit "r")pc)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:has_word d(strlit "q")row)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(seq_done _ _ _ _ Tail4)as(e & Compact & Tail5);destruct(seq_done _ _ _ _ Tail5)as(f & Inc3 & Inc4).
destruct(budget_finish_call d e (loc "q")(loc "r") row pc (mapped_preserved _ _ _ _ Data Ma) Qd Rd ltac:(lia) ltac:(lia) Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Qe:has_word e(strlit "q")row)by(unfold has_word;rewrite Le by discriminate;exact Qd).
pose proof(copy_width_effect "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(assignment_state _ _ _ _ Inc4)as(z & ReadI & ->).
assert(Ie:has_word e(strlit "i")(n2w i)).
{ unfold has_word;rewrite Le by discriminate;unfold d;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact I. }
lazymatch type of ReadI with eval ?y _=_=>assert(Iy:has_word y(strlit "i")(n2w i))by at_words end.
rewrite(increment_eval _ _ _ _ Iy),word_add_n2w in ReadI;injection ReadI as <-.
exists(row+n2w h)%w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite frame_slot_offset by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
split;[|at_words].
intros addr Low;change(memory e addr=memory s addr).
rewrite Keep by(destruct Low;[left|right];lia);change(memory c addr=memory s addr).
rewrite C by(destruct Low;[left|right];lia);apply A;destruct Low;[left|right];lia.
Qed.
End Qcey.

Module Qcez.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import QbE QY Qhv.

Import QaoM QaF5 QatO Qbul QU.

Import QaYy QnG Qg7 QfG.

Import QcMj Qa8.

Theorem indexed_receipt_loop {F} g body n (I:N->state 64 F->Prop):
ordinary_with_bytes body=true ->
(forall j s,j<=n ->I j s ->eval s g=Some(ValWord(if j<?n then n2w 1 else n2w 0))) ->
(forall j s,j<=n ->I j s ->I j(dec_clock s)) ->
(forall j s t,j<n ->I j s ->evaluate(body,s)=(None,t) ->I(j+1)t) ->
forall s t,I 0 s ->evaluate(While g body,s)=(None,t) ->I n t.
Proof.
intros Safe Guard Tick Step s t.
generalize(N.le_0_l n);generalize 0 as i.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> i Le Is Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite(Guard i s Le Is)in Run.
destruct(N.ltb_spec i n)as[L|Ge].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
+ pose proof(byte_flow_sound body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
+ pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
exact(IH(clock u)ltac:(lia)u eq_refl (i+1)ltac:(lia)(Step i _ _ L (Tick i s Le Is) B) Run).
- assert(i=n)by lia;subst i;injection Run as <-;exact Is.
Qed.

Definition topic_written {F}(start s:state 64 F) base j:=
mapped s /\has_word s(strlit "j")(n2w j) /\
(exists p,has_word s(strlit "t")p /\w2n p=base+j*33) /\
globals s=globals start /\unchanged_around_bytes start s base(j*33) /\
forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.

Lemma topic_written_next {F}(start s u:state 64 F) base j:
base+(j+1)*33+128<dimword 64 ->topic_written start s base j ->
evaluate(topic_step,s)=(None,u) ->topic_written start u base(j+1).
Proof.
intros Fit (M & J & (p & P & Bound) & G & Mem & Local) Run.
destruct(seq_done _ _ _ _ Run)as(x & Call & Tail);destruct(seq_done _ _ _ _ Tail)as(y & Advance & Inc).
destruct(receipt_fixed_call s x (loc "t") topic_source 32 p M P ltac:(lia) ltac:(lia) Call)as(W & End & Gx & Writes & Kept).
assert(Px:has_word x(strlit "t")p)by(unfold has_word;rewrite Kept by discriminate;exact P).
destruct(assignment_state _ _ _ _ Advance)as(v & Read & ->);cbn [eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-.
destruct(assignment_state _ _ _ _ Inc)as(z & Z & ->).
assert(Jx:has_word x(strlit "j")(n2w j))by(unfold has_word;rewrite Kept by discriminate;exact J).
lazymatch type of Z with eval ?y _=_=>assert(Jy:has_word y(strlit "j")(n2w j))by at_words end.
rewrite(increment_eval _ _ _ _ Jy),word_add_n2w in Z;injection Z as <-.
split;[exact(mapped_preserved _ _ _ _ Run M)|split;[at_words|split]].
- exists(p+n2w 33)%w;split;[at_words|rewrite frame_slot_offset by lia;lia].
- split;[exact(eq_trans Gx G)|split].
+ intros a A;change(memory x a=memory start a);rewrite Writes by(destruct A;[left|right];lia).
apply Mem;destruct A;[left|right];lia.
+ intros k Kt Kj Kw;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with |- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.

Theorem topic_written_all {F}(s t:state 64 F) p n:
mapped s ->has_word s(strlit "t")p ->has_word s(strlit "nt")(n2w n) ->has_word s(strlit "j")(n2w 0) ->
n<=1048576 ->w2n p+n*33+128<dimword 64 ->
evaluate(While topic_guard topic_step,s)=(None,t) ->topic_written s t(w2n p)n.
Proof.
intros M P Nt J Lim Fit.
refine(indexed_receipt_loop topic_guard topic_step n (fun i u=>topic_written s u(w2n p)i)eq_refl _ _ _ s t _).
- intros i u Le (_ & I & _ & _ & _ & Local).
assert(Nu:has_word u(strlit "nt")(n2w n))by(unfold has_word;rewrite Local by discriminate;exact Nt).
unfold topic_guard;rewrite(eval_cmp_less u(loc "j")(loc "nt")(n2w i)(n2w n) I Nu),small_lt_warm by lia;reflexivity.
- intros;assumption.
- intros i u v L;apply topic_written_next;lia.
- split;[exact M|split;[exact J|split;[exists p;split;[exact P|lia]|]]].
split;[reflexivity|split;[intros a _;reflexivity|intros;reflexivity]].
Qed.
End Qcez.

Module QaEH.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import QbE QY Qhv.

Import QaoM QaF5 QatO Qbul QU.

Import QbYg QaYy Qa8.

Import Qcey Qcez.

Definition log_cell_free (lo hi:N)(a:word 64):=w2n a+8<=lo \/hi<=w2n a.

Theorem budget_row_written {F}(s t:state 64 F) q data i:
mapped s ->has_word s(strlit "q")q ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
let item:=log_record_at s data i in let size:=row_size_at s data i in
w2n q+size<=heapEnd ->w2n(load_table(memory s)item 16)<=1048576 ->
log_cell_free(w2n q)(w2n q+size)(item+n2w 16)%w ->
log_cell_free(w2n q)(w2n q+size)(item+n2w 32)%w ->
evaluate(log_entry_body,s)=(None,t) ->
exists next,has_word t(strlit "q")next /\w2n q<=w2n next<=w2n q+size /\
globals t=globals s /\unchanged_around_bytes s t(w2n q)size /\has_word t(strlit "i")(n2w(i+1)).
Proof.
intros M Q P I item size Max Nt A16 A32 Run.
unfold log_cell_free in A16,A32.
set(top:=load_table(memory s)item 16)in *;set(len:=load_table(memory s)item 32)in *.
assert(Size:size=64+w2n top*33+w2n len)by reflexivity.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(normal_decl _ _ _ _ _ _ Run)as(logval & z & ReadLog & Run1 & ->).
assert(Logval:logval=ValWord item)by exact(budget_read s data i _ P I ReadLog).
destruct(normal_decl _ _ _ _ _ _ Run1)as(r & z1 & Read & Run2 & ->).
set(u:=set_var(strlit "log")logval s)in *.
assert(Qu:has_word u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(increment_eval _ _ _ _ Qu)in Read;injection Read as <-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in *.
assert(R:w2n r=w2n q+9)by(unfold r;apply frame_slot_offset;lia).
destruct(normal_bind _ _ _ _ _ _ _ Run2)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & Tail & ->).
change(OPT_MMAP(eval b)[loc "r";log_field 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:has_word b(strlit "r")r)by(unfold b;at_words).
cbn [OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(log_field 0))as[src|]in Args;[|discriminate Args];injection Args as <-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with (code b) in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")r)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w 20))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(access_string_output entry mid r (n2w 20) val M D Nn ltac:(change(9<=20<=55);lia) ltac:(lia) Call)as(Val & Fit & G & W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in *.
destruct(seq_done _ _ _ _ Tail)as(d & Advance & Decl).
assert(Rc:has_word c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:has_word c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(copy_width_effect "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in *.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply frame_slot_offset;lia).
destruct(normal_decl _ _ _ _ _ _ Decl)as(v & z2 & V & Decl2 & ->);assert(Vr:has_word d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as <-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in *.
destruct(normal_decl _ _ _ _ _ _ Decl2)as(v & z3 & V & Decl3 & ->).
assert(Re:has_word e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(increment_eval _ _ _ _ Re)in V;injection V as <-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in *.
destruct(normal_decl _ _ _ _ _ _ Decl3)as(nt & z4 & ReadNt & Decl4 & ->).
destruct(normal_decl _ _ _ _ _ _ Decl4)as(j & z5 & ReadJ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq(While topic_guard topic_step)finish_log_row,head)=(None,z5))in Both.
destruct(seq_done _ _ _ _ Both)as(v & Loop & Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply frame_slot_offset;lia).
assert(Hp:has_word head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:has_word head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:has_word head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(mapped_preserved _ _ _ _ Call M).
assert(Lf:has_word f(strlit "log")item)by(unfold f,e,d,c,b,u;rewrite Logval;at_words).
pose proof(budget_field f item 16 nt Lf ReadNt)as TN.
unfold load_table in TN;change(memory f)with(memory mid)in TN.
change(unchanged_around_bytes s mid(w2n r)21)in W.
rewrite W in TN by(destruct A16;[left|right];lia).
change(nt=ValWord top)in TN.
assert(Nh:has_word head(strlit "nt")(n2w(w2n top)))by(unfold head;rewrite n2w_w2n,TN;at_words).
assert(Jh:has_word head(strlit "j")(n2w 0))by(unfold head;injection ReadJ as <-;at_words).
destruct(topic_written_all head v ptr (w2n top) Mh Hp Nh Jh Nt ltac:(lia) Loop)
as(Mv & _ & (endp & End & Interval) & Gv & Mem & Local).
assert(Qv:has_word v(strlit "q")q)by(unfold has_word;rewrite Local by discriminate;exact Hq).
assert(Tv:has_word v(strlit "tstart")ts)by(unfold has_word;rewrite Local by discriminate;exact Ht).
assert(Lv:has_word v(strlit "log")item)by(unfold has_word;rewrite Local by discriminate;unfold head;at_words).
assert(Iv:has_word v(strlit "i")(n2w i))by(unfold has_word;rewrite Local by discriminate;unfold head,f,e,d,c,b,u;at_words).
assert(Field:load_table(memory v)item 32=len).
{ unfold load_table;rewrite Mem by(destruct A32;[left|right];lia).
change(memory head)with(memory mid);rewrite W by(destruct A32;[left|right];lia);reflexivity. }
destruct(budget_row_finish v z5 q ts endp item len i Mv Qv Tv End Lv Iv Field
ltac:(destruct A32;[left|right];lia) ltac:(lia) ltac:(lia) ltac:(lia) Finish)as(next & Result & Bound & Gz & Old & Iz).
exists next;split;[repeat (apply leave_word;[discriminate|]);exact Result|split;[lia|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
split;[|repeat (apply leave_word;[discriminate|]);exact Iz].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by(destruct Low;[left|right];lia).
change(memory mid a=memory s a);apply W;destruct Low;[left|right];lia.
Qed.
End QaEH.

Module Qcpa.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import QbE QY Qhv.

Import QaoM QaF5 QatO Qbul QU.

Import QbYg QaYy Qa8.

Import Qcey Qcez.

Import QaEH Qayj QbUS.

Lemma budget_order {F}(s:state 64 F)data i n:
i<=n ->log_budget s data i<=log_budget s data n.
Proof.
revert i;induction n as[|n IH]using N.peano_ind.
- intros i Le;assert(i=0)by lia;subst;lia.
- intros i Le;destruct(N.eq_dec i(N.succ n))as[->|H];[lia|].
specialize(IH i ltac:(lia));rewrite <-N.add_1_r,budget_next;lia.
Qed.

Definition log_sources {F}(s:state 64 F)data n lo hi:=
forall i,i<n ->let row:=log_record_at s data i in
log_cell_free lo hi(data+n2w(i*8))%w /\
log_cell_free lo hi(row+n2w 16)%w /\log_cell_free lo hi(row+n2w 32)%w.

Definition row_progress {F}(orig:state 64 F)data n base i (s:state 64 F):=
mapped s /\has_word s(strlit "p")data /\has_word s(strlit "n")(n2w n) /\
has_word s(strlit "i")(n2w i) /\globals s=globals orig /\
unchanged_around_bytes orig s base(log_budget orig data i) /\
exists p,has_word s(strlit "q")p /\base+9<=w2n p<=base+log_budget orig data i.

Lemma row_progress_step {F}(orig s t:state 64 F)data n base i:
row_limits orig data n ->base+log_budget orig data n<=heapEnd ->
log_sources orig data n base(base+log_budget orig data n) ->
i<n ->row_progress orig data n base i s ->evaluate(log_entry_body,s)=(None,t) ->
row_progress orig data n base(i+1)t.
Proof.
intros Limits Room Sources L (M & P & Nn & I & G & Old & q & Q & Bound) Run.
destruct(Sources i L)as(Arr & A & B);unfold log_cell_free in Arr,A,B.
pose proof(budget_order orig data (i+1)n ltac:(lia))as Max;rewrite budget_next in Max.
assert(R:log_record_at s data i=log_record_at orig data i).
{ unfold log_record_at,load_table;rewrite Old by lia;reflexivity. }
assert(Keep:forall off,off=16 \/off=32 ->
load_table(memory s)(log_record_at s data i)off=load_table(memory orig)(log_record_at orig data i)off).
{ intros off [->| ->];rewrite R;unfold load_table at 1 2;rewrite Old by lia;reflexivity. }
assert(Size:row_size_at s data i=row_size_at orig data i).
{ unfold row_size_at;rewrite (Keep 16 (or_introl eq_refl)),(Keep 32 (or_intror eq_refl));reflexivity. }
destruct(budget_row_written s t q data i M Q P I ltac:(lia)
ltac:(rewrite(Keep 16 (or_introl eq_refl));exact(proj1(proj2 Limits i L)))
ltac:(unfold log_cell_free;rewrite R;lia) ltac:(unfold log_cell_free;rewrite R;lia) Run)
as(next & Next & Span & Gt & W & J).
split;[exact(mapped_preserved _ _ _ _ Run M)|].
split;[unfold has_word;rewrite(framed_sound(strlit "p")log_entry_body eq_refl _ _ _ Run Logic.I);exact P|].
split;[unfold has_word;rewrite(framed_sound(strlit "n")log_entry_body eq_refl _ _ _ Run Logic.I);exact Nn|].
split;[exact J|split;[exact(eq_trans Gt G)|]].
rewrite budget_next;split;[|exists next;split;[exact Next|lia]].
intros addr H;rewrite W by lia;apply Old;lia.
Qed.

Theorem row_progress_all {F}(orig s t:state 64 F)data n base:
row_limits orig data n ->base+log_budget orig data n<=heapEnd ->
log_sources orig data n base(base+log_budget orig data n) ->
row_progress orig data n base 0 s ->evaluate(log_rows,s)=(None,t) ->
row_progress orig data n base n t.
Proof.
intros Limits Room Sources.
refine(indexed_receipt_loop (Cmp asm.Less(loc "i")(loc "n")) log_entry_body n (row_progress orig data n base) eq_refl _ _ _ s t).
- intros i u Le (_ & _ & Nn & I & _);pose proof(proj1 Limits).
rewrite(eval_cmp_less u(loc "i")(loc "n")(n2w i)(n2w n) I Nn),small_lt_warm by lia;reflexivity.
- intros;assumption.
- intros i u v L;apply(row_progress_step orig u v data n base i Limits Room Sources L).
Qed.
End Qcpa.

Module QdzD.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import QbE QY Qhv.

Import QaoM QaF5 QatO Qbul QU.

Import QbYg QaYy Qa8.

Import Qcey Qcez.

Import QaEH Qayj QbUS.

Import Qcpa.

Theorem encoded_logs_budget {F}(s t:state 64 F) dst logs ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "logs")logs ->
row_limits s(log_data_at s logs)(log_count_at s logs) ->
w2n dst+receipt_budget s logs<=heapEnd ->
log_sources s(log_data_at s logs)(log_count_at s logs)(w2n dst)(w2n dst+receipt_budget s logs) ->
evaluate(function_body guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->
exists size,1<=size<=receipt_budget s logs /\ret=ValWord(n2w size) /\globals t=globals s /\
unchanged_around_bytes s t(w2n dst)(receipt_budget s logs).
Proof.
intros M D L Limits Room Sources Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n & z & Nread & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & Pread & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q & z2 & Read & Run3 & ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in * end.
assert(Du:has_word u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(increment_eval _ _ _ _ Du)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i & z3 & Iread & Run4 & ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq log_rows finish_logs,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(seq_return_after log_rows finish_logs head z3 ret (fun a b w E=>byte_flow_sound log_rows eq_refl a b _ E) Run4)as(v & Loop & Tail).
assert(Dh:has_word head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:has_word head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply frame_slot_offset;lia).
pose proof(QatO.loaded_word _ _ _ _ _ (increment_eval s _ _ (n2w 8) L)(QbE.loaded_word _ _) Nread)as NE.
change(n=ValWord(load_table(memory s)logs 8))in NE.
lazymatch type of Pread with eval ?st _=_=>set(u0:=st)in * end.
assert(Lu:has_word u0(strlit "logs")logs)by(unfold u0;at_words).
pose proof(QatO.loaded_word _ _ _ _ _ (increment_eval u0 _ _ (n2w 0) Lu)(QbE.loaded_word _ _) Pread)as PE.
change(p=ValWord(log_data_at s logs))in PE.
assert(Init:row_progress s(log_data_at s logs)(log_count_at s logs)(w2n dst)0 head).
{ split;[exact M|split;[unfold head,u;rewrite PE;at_words|]].
split;[unfold log_count_at;rewrite n2w_w2n;unfold head,u,u0;rewrite NE;at_words|].
split;[unfold head;injection Iread as <-;at_words|].
split;[reflexivity|split;[intros a _;reflexivity|exists base;split;[exact Q|]]].
change(w2n dst+9<=w2n base<=w2n dst+16);lia. }
destruct(row_progress_all s head v _ _ _ Limits Room Sources Init Loop)
as(Mv & _ & _ & _ & Gv & Mem & endp & E & Bound).
change(w2n dst+9<=w2n endp<=w2n dst+receipt_budget s logs)in Bound.
assert(Dv:has_word v(strlit "dst")dst)by(unfold has_word;rewrite(framed_sound(strlit "dst")log_rows eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & R & ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(De:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:has_word entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(finish_list_reserved_range entry mid dst payload val Mv De Ee ltac:(lia) Call)as(-> & G & W).
set(size:=header_width(n2w payload)+payload)in *.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn [eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return _ _ _ _ _ Result R)as(-> & ->).
pose proof(header_width_bounds(n2w payload));exists size;split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(destruct Low;[left|right];lia);exact(Mem addr Low).
Qed.
End QdzD.

Module Qauo.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import QbE QY Qhv.

Import QaoM QaF5 QatO Qbul QU.

Import QbYg QaYy Qa8.

Import Qcey Qcez.

Import QaEH Qayj QbUS.

Import Qcpa.


Definition log_layout {F}(s:state 64 F) logs (safe:word 64 -> Prop):=
safe(logs+n2w 0)%w /\safe(logs+n2w 8)%w /\
row_limits s(log_data_at s logs)(log_count_at s logs) /\
forall i,i<log_count_at s logs ->
let data:=log_data_at s logs in let row:=log_record_at s data i in
safe(data+n2w(i*8))%w /\safe(row+n2w 16)%w /\safe(row+n2w 32)%w.

Lemma layout_sources {F}(s:state 64 F) logs safe lo hi:
log_layout s logs safe ->(forall a,safe a ->log_cell_free lo hi a) ->
log_sources s(log_data_at s logs)(log_count_at s logs)lo hi.
Proof.
intros (_&_&_&Rows) Free i L;specialize(Rows i L);cbn zeta in *;intuition.
Qed.

Lemma log_layout_frame {F}(s t:state 64 F) logs safe:
log_layout s logs safe ->(forall a,safe a ->memory t a=memory s a) ->
log_layout t logs safe /\receipt_budget t logs=receipt_budget s logs.
Proof.
intros (D&C&(Nmax&Limits)&Rows) Keep.
assert (Data: log_data_at t logs=log_data_at s logs).
{ unfold log_data_at,load_table;rewrite Keep by exact D;reflexivity. }
assert (Count: log_count_at t logs=log_count_at s logs).
{ unfold log_count_at,load_table;rewrite Keep by exact C;reflexivity. }
set (p:=log_data_at s logs) in *.
set (n:=log_count_at s logs) in *.
assert (Row: forall i,i<n ->log_record_at t p i=log_record_at s p i).
{ intros i L;unfold log_record_at,load_table;rewrite Keep by exact(proj1(Rows i L));reflexivity. }
assert (Fields: forall i,i<n ->forall k,k=16 \/ k=32 ->
load_table(memory t)(log_record_at s p i)k=load_table(memory s)(log_record_at s p i)k).
{ intros i L k K;destruct(Rows i L)as(_&X&Y);unfold load_table;
destruct K as [-> | ->];rewrite Keep by assumption;reflexivity. }
unfold log_layout,receipt_budget;rewrite Data,Count;split.
- split;[exact D|];split;[exact C|];split.
+ split;[exact Nmax|];intros i L;cbn zeta;rewrite Row by exact L.
rewrite (Fields i L 16),(Fields i L 32) by auto;apply Limits;exact L.
+ intros i L;cbn zeta;rewrite Row by exact L;exact(Rows i L).
- assert (B:forall i,i<=n ->log_budget t p i=log_budget s p i).
{ intro i;induction i as[|i IH] using N.peano_ind;intro L;[reflexivity|].
rewrite <-N.add_1_r,!budget_next,IH by lia.
assert (L0:i<n) by lia;unfold row_size_at;rewrite Row by lia.
rewrite (Fields i L0 16),(Fields i L0 32) by auto;reflexivity. }
apply B;lia.
Qed.

Import QdzD Qbjn Qc9 QmB.
Lemma budget_logs_call {F}(s t:state 64 F) p logs:
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "logs")logs ->
row_limits s(log_data_at s logs)(log_count_at s logs) ->
w2n p+receipt_budget s logs<=heapEnd ->
log_sources s(log_data_at s logs)(log_count_at s logs)(w2n p)(w2n p+receipt_budget s logs) ->
evaluate(receipt_logs_write,s)=(None,t) ->
exists size,has_word t(strlit "w")(n2w size) /\1<=size<=receipt_budget s logs /\globals t=globals s /\unchanged_around_bytes s t (w2n p)(receipt_budget s logs) /\
forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Logs Lim Fit Free Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn [OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;change(eval s(loc "logs")=Some(ValWord logs))in Logs;rewrite Logs in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(function_body guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert (B:receipt_budget entry logs=receipt_budget s logs).
{ unfold receipt_budget,log_budget;change (row_prefix entry (log_data_at s logs) (N.to_nat(log_count_at s logs))=row_prefix s (log_data_at s logs) (N.to_nat(log_count_at s logs))).
generalize(N.to_nat(log_count_at s logs));intro i;induction i;[reflexivity|cbn[row_prefix];rewrite IHi;reflexivity]. }
pose proof(encoded_logs_budget entry z p logs val M D L Lim)as E;rewrite B in E.
destruct(E Fit Free Run)as(k & Lo & -> & G & W).
exists k;split;[at_words|split;[exact Lo|split;[exact G|split;[exact W|]]]].
intros key K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qauo.

Module QbkU.
Import QaJa.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import QbUS Qc9 QmB.
Import Qbjn.
Import QaPC QbYg Qayj Qauo QaEH Qcpa.
Lemma optional_tag_frame {F} g val yes no (s t:state 64 F) buf ret:
has_word s(strlit "start")(buf+n2w 1)%w ->
evaluate(Seq(If g(Seq(StoreByte tag_byte_addr val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\unchanged_around_bytes s t (w2n buf) 1.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn [evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(after_byte_store _ _ _ _ _ _ Body)as(u & Put & R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s tag_byte_addr=Some(ValWord buf))by(unfold tag_byte_addr;cbn [eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(byte_write_range _ _ _ _ buf (w2n buf) 1 D ltac:(lia) Put)as(_ & Gl & W);split;[exact Gl|exact W].
- destruct(seq_done _ _ _ _ Body)as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn [evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Theorem budget_receipt_tail {F}(s t:state 64 F) buf p g yes no ret logs cap (safe:word 64 -> Prop):
mapped s ->has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")p ->
w2n buf+10<=w2n p ->w2n p<=w2n buf+24 ->
has_word s(strlit "logs")logs ->log_layout s logs safe ->(forall a,safe a ->log_cell_free(w2n buf)cap a) ->
w2n buf+receipt_budget s logs+400<=cap ->cap<=heapEnd ->
evaluate(finish_receipt_tail g yes no,s)=(Some(panSem.Return ret),t) ->
unchanged_around_bytes s t (w2n buf)(cap-w2n buf).
Proof.
intros M S P Low Fit L Layout Protect Room Cap Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returning_sequence receipt_bloom_write _ _ _ _ eq_refl Run)as(a & Bloom & Rest).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Rest)as(b & Inc & Tail).
destruct(budget_data_call s a (loc "p")(loc "bloom")(Const(n2w 256)) p M P ltac:(lia) Bloom)as(n & Wa & N & End & Ga & A & (len & Read & Size) & La).
change(Some(ValWord(n2w 256:word 64))=Some(ValWord len))in Read;injection Read as <-.
change(n<=265)in Size.
unfold string_frontier in End.
assert(Pa:has_word a(strlit "p")p)by(unfold has_word;rewrite La by discriminate;exact P).
pose proof(copy_width_effect "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in *.
assert(B:has_word b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply frame_slot_offset;lia).
assert(Sb:has_word b(strlit "start")(buf+n2w 1)%w)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(returning_sequence receipt_logs_write _ _ _ _ eq_refl Tail)as(c & Logs & Rest2).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Rest2)as(d & Inc2 & Tail2).
assert(Ma:mapped a)by exact(mapped_preserved _ _ _ _ Bloom M).
assert (Lb:has_word b(strlit "logs")logs)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact L).
destruct(log_layout_frame s b logs _ Layout ltac:(intros addr Free;apply Protect in Free;unfold log_cell_free in Free;apply A;lia))as(LayoutB & EqB).
pose proof(layout_sources b logs _ (w2n pb)(w2n pb+receipt_budget b logs) LayoutB
ltac:(intros addr Free;apply Protect in Free;unfold log_cell_free in *;lia)) as Sources.
destruct(budget_logs_call b c pb logs Ma B Lb (proj1(proj2(proj2 LayoutB))) ltac:(lia) Sources Logs)as(k & Wc & K & Gc & C & Lc).
assert(Pc:has_word c(strlit "p")pb)by(unfold has_word;rewrite Lc by discriminate;exact B).
pose proof(copy_width_effect "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in *.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply frame_slot_offset;lia).
assert(D:has_word d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:has_word d(strlit "start")(buf+n2w 1)%w)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply frame_slot_offset;lia).
destruct(returning_sequence(finish_at "start" "p") _ _ _ _ eq_refl Tail2)as(e & Compact & Tag).
destruct(budget_finish_call d e (loc "start")(loc "p")(buf+n2w 1)%w pd (mapped_preserved _ _ _ _ Logs Ma) Sd D ltac:(lia) ltac:(lia) Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Se:has_word e(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite Le by discriminate;exact Sd).
destruct(optional_tag_frame _ _ _ _ e t buf ret Se Tag)as(_ & W).
intros addr Away;rewrite W,Keep by lia;change(memory c addr=memory s addr).
rewrite C by lia;apply A;lia.
Qed.
End QbkU.

Module QdzE.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import ast.
Import QaRx Qbjw Qa8.

Lemma masked_bit {F}(s:state 64 F)e bit:
eval s(Op asm.And[e;Const(n2w 2047)])=Some bit ->
exists w,bit=ValWord w /\w2n w<=2047.
Proof.
cbn[eval OPT_MMAP];destruct(eval s e)as[[[v]| | ]|];try discriminate.
intro E;change(Some(ValWord(n2w(N.land(w2n v)(N.ones 11))))=Some bit)in E.
rewrite N.land_ones in E;injection E as <-;eexists;split;[reflexivity|].
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;pose proof(N.mod_lt(w2n v)(2^11)ltac:(discriminate));change(2^11)with 2048 in *;lia).
pose proof(N.mod_lt(w2n v)2048 ltac:(discriminate));change(2^11)with 2048;lia.
Qed.
Lemma bounded_bloom_bit {F}(s t:state 64 F) bloom:
has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(bloom_bits,s)=(None,t) ->has_word t(strlit "bloom")bloom /\unchanged_around_bytes s t (w2n bloom)256.
Proof.
intros B Fit Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(bit & z & Bit & Run1 & ->).
destruct(normal_decl _ _ _ _ _ _ Run1)as(index & z1 & Idx & Run2 & ->).
destruct(normal_decl _ _ _ _ _ _ Run2)as(byte & z2 & Shift & Run3 & ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in * end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn [eval loc]in Shift;unfold u in Shift;cbn [set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct(masked_bit _ _ _ Bit)as(x & -> & Small).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Idx;rewrite FLOOKUP_UPDATE in Idx.
change(Some(ValWord(n2w 2047-x)%w)=Some index)in Idx;injection Idx as <-.
injection Shift as <-.
set(w:=(n2w 2047-x)%w).
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=255).
{ unfold offset;rewrite w2n_lsr;change(w2n w/8<=255).
unfold w;rewrite word_sub_n2w by exact Small.
change(w2n(n2w 2047:word 64))with 2047;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(normal_decl _ _ _ _ _ _ Run3)as(bv & z3 & _ & Stage & ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(seq_done _ _ _ _ Stage)as(a & Store & Advance);destruct(assignment_state _ _ _ _ Advance)as(v & _ & ->).
assert(Bh:has_word head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:has_word head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn [eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite <-(n2w_w2n offset)at 1;apply frame_slot_offset;lia).
destruct(byte_write_range _ _ _ _ _ (w2n bloom+w2n offset) 1 Addr ltac:(lia) Store)as(L & _ & W).
split;[repeat (apply leave_word;[discriminate|]);unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;destruct Low;[left|right];lia.
Qed.
Theorem bounded_bloom_loop {F}(s t:state 64 F) bloom:
has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(While bloom_guard bloom_bits,s)=(None,t) ->unchanged_around_bytes s t (w2n bloom)256.
Proof.
intros B Fit Run;assert(Inv:has_word t(strlit "bloom")bloom /\unchanged_around_bytes s t (w2n bloom)256).
{ refine(normal_while_invariant(fun u=>has_word u(strlit "bloom")bloom /\unchanged_around_bytes s u (w2n bloom)256) bloom_guard bloom_bits eq_refl (fun _ H=>H) _ s t _ Run).
- intros u v(U & Old) E;destruct(bounded_bloom_bit u v bloom U Fit E)as(V & W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
Qed.
End QdzE.

Module QaNy.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRx QarB QazN Qae Qaqa QsM QeE QbU QaG Qa1 Qag QmB.
Import QdzE QaTy QaUt Qlo.
Lemma bloom_digest_high {F}(s t:state 64 F) st pad front dst n:
mapped s ->keccak_scratch_layout s st pad front ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(bloom_digest_call,s)=(None,t) ->
forall a,w2n front<=w2n a ->w2n dst+32<=w2n a ->memory t a=memory s a.
Proof.
intros M (St & Pad & Al & Ap & Sp & Pf) Nn Out Fit Room Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry z st pad dst n val (proj1 M) St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia) ltac:(pose proof(w2n_lt front);lia) Room Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem add_to_bloom_high {F}(s t:state 64 F) hp bloom st pad front n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "n")(n2w n) ->n<dimword 64 ->has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(function_body guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
forall a,w2n front<=w2n a ->w2n heap_limit<=w2n a ->w2n bloom+256<=w2n a ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(hash_mark_binding _ _ _ hp ret M Heap Run)as(b & fin & Mb & Lb & Data & Alloc & End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Gb;exact Heap).
destruct(exact_allocate_binding b fin (strlit "h")(Const(n2w 32)) _ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity) eq_refl Alloc)as(c & last & Mc & Lc & Mem & Hc & Room & Top & Body & Last & _ & Gc).
destruct(returning_sequence bloom_digest_call _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Nc:has_word c(strlit "n")(n2w n))by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:has_word c(strlit "bloom")bloom)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:has_word c(strlit "h")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(bloom_digest_high c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in *;pose proof(w2n_lt heap_limit);lia) Hash)as W.
assert(Bu:has_word u(strlit "bloom")bloom)by(unfold has_word;rewrite(framed_sound(strlit "bloom")bloom_digest_call eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx & z & _ & Both & ->).
set(head:=set_var(strlit "idx")idx u)in *;assert(Bh:has_word head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(seq_return_after (While bloom_guard bloom_bits) _ head z ret (fun a b w E=>byte_flow_sound (While bloom_guard bloom_bits) eq_refl a b _ E) Both)as(v & Loop & Tail2).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail2)as(e & Release & R).
pose proof(mapped_preserved _ _ _ _ Hash Mc)as Mu;pose proof(mapped_preserved _ head _ _ Loop Mu)as Mv.
pose proof(release_mark_memory v e (proj1 Mv) Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(bounded_bloom_loop head v bloom Bh Cap Loop a (or_intror Older));change(memory u a=memory s a);rewrite W,Mem by lia;exact(f_equal(fun x=>fst x a)Data).
Qed.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n heap_limit.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n heap_limit<=w2n addr.
Hypothesis Olow:w2n out+256<=w2n addr.
Definition bloom_inv (s:state 64 F):=mapped s /\has_word s(strlit "out")out /\heap_ptr_at s hp /\
keccak_scratch_layout s st pad front /\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(leave_local s t k).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[apply leave_word;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & _ & Tail & ->);apply bloom_leave;[exact K|apply(Step _ _ (bloom_set _ _ _ K Inv) Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(seq_done _ _ _ _ Run)as(u & A & B);exact(Q _ _ (P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(normal_while_invariant bloom_inv g p Safe (fun _ H=>H) Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(assignment_state _ _ _ _ Run)as(v & _ & ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t (M & O & H & S & W) Call;pose proof(mapped_preserved _ _ _ _ Call M)as Mt.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn [OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(function_body guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(B:has_word entry(strlit "bloom")out)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w width))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(add_to_bloom_restores_heap entry z hp val M H Hi Run)|split;[exact(returned_bloom_sponge entry z st pad front val (proj1 M) S Run)|]]]].
exact(eq_trans(add_to_bloom_high entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(function_body guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn [first_loop function_body guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem logs_bloom_high {F}(s t:state 64 F) hp out st pad front ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "out")out ->w2n out<=heapEnd ->
evaluate(function_body guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n heap_limit<=w2n addr ->w2n out+256<=w2n addr ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(returning_sequence(dynamic_clear(loc "out")(Const(n2w 256))) _ _ _ _ eq_refl Run)as(u & Clear & Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(dynamic_clear_range s u (loc "out")(Const(n2w 256)) out 256 (proj1 M) O eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear)as(L & G & W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n & z & _ & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & _ & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i & z2 & _ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(seq_return_after bloom_rows _ head z2 ret (fun a b w E=>byte_flow_sound bloom_rows eq_refl a b _ E) Both)as(v & Loop & Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Clear M).
assert(Bh:has_word head(strlit "out")out)by(unfold head,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:heap_ptr_at head hp)by(change(heap_ptr_at u hp);unfold heap_ptr_at;rewrite G;exact H).
assert(Sh:keccak_scratch_layout head st pad front)by(change(keccak_scratch_layout u st pad front);unfold keccak_scratch_layout;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;right;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End QaNy.

Module QatC.
Import QaJa.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRx QarB QazN Qae Qaqa QsM QeE QbU QaG Qa1 Qag QmB.
Import QaTy Qj6 Qah Qie.
Import QaUt Qlo.
Import QarG QaPC.

Import QaRy QbkU QaNy Qayj Qauo QaEH.

Definition receipt_source (front buf a:word 64):=
w2n front<=w2n a /\ log_cell_free (w2n buf)(w2n heap_limit) a.
Lemma budget_bloom_scope {F}(s t:state 64 F) hp buf p st pad front g y no ret logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")p ->
w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=w2n buf+24 ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
evaluate(receipt_bloom_scope g y no,s)=(Some(panSem.Return ret),t) ->
forall addr,receipt_source front buf addr ->memory t addr=memory s addr.
Proof.
intros M H Fit S Start P Older Lo Bound Logs Data Budget Run.
destruct(exact_allocate_binding s t (strlit "bloom")(Const(n2w 256)) _ 256 hp ret M H Fit ltac:(vm_compute;reflexivity) eq_refl Run)as(b & fin & Mb & L & Mem & Hb & Room & Top & Body & Last & _ & G).
destruct(returning_sequence receipt_bloom_call _ _ _ _ eq_refl Body)as(u & Call & Tail).
assert(Ob:has_word b(strlit "bloom")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:has_word b(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:has_word b(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:keccak_scratch_layout b st pad front)by(unfold keccak_scratch_layout in *;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Call Mb).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Bloom & _ & Exit).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Ob in Args;assert(Lb:has_word b(strlit "logs")logs)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Logs).
rewrite Lb in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(O:has_word entry(strlit "out")hp)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
assert(Keep:forall a,receipt_source front buf a ->memory u a=memory s a).
{ intros a (High&Free);rewrite Exit;change(memory z a=memory s a).
transitivity(memory entry a);[|exact(f_equal(fun m=>m a)Mem)].
destruct Free as[Low|Hi].
- exact(logs_bloom_frame entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia) Bloom a High ltac:(lia) ltac:(lia)).
- exact(logs_bloom_high entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia) Bloom a High Hi ltac:(lia)). }
destruct(log_layout_frame s u logs _ Data Keep)as(DataU&Eq).
pose proof(budget_receipt_tail u fin buf p g y no ret logs (w2n heap_limit) _ Mu
ltac:(rewrite Exit;exact Sb) ltac:(rewrite Exit;exact Pb) Lo Bound ltac:(rewrite Exit;exact Lb)
DataU (fun a K=>proj2 K) ltac:(lia) Cap Tail)as Frame.
intros a Safe;rewrite Last,Frame;[apply Keep;exact Safe|destruct Safe as(_&Free);unfold log_cell_free in Free;lia].
Qed.
End QatC.

Module QbD7.
Import QaJa.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRx QarB QazN Qae Qaqa QsM QeE QbU QaG Qa1 Qag QmB.
Import QaTy Qj6 Qah Qie.
Import QaUt Qlo.
Import QarG QaPC.
Import QaRy QaxP Qbjn.

Import QatC QbuY Qauo Qayj QaEH.
Lemma status_frame {F}(s t:state 64 F)g p:has_word s(strlit "p")p ->
evaluate(receipt_status g,s)=(None,t) ->
locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\unchanged_around_bytes s t (w2n p) 1.
Proof.
intros P Run;assert(Arm:forall n,evaluate(status_arm n,s)=(None,t) ->locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\unchanged_around_bytes s t(w2n p) 1).
{ intros n E;destruct(seq_done _ _ _ _ E)as(u & Put & SetW);destruct(assignment_state _ _ _ _ SetW)as(v & [= <-] & ->).
destruct(byte_write_range (loc "p") _ _ _ p (w2n p) 1 P ltac:(lia) Put)as(L & G & W).
split;[cbn [set_var set_locals locals];now rewrite L|split;[exact G|exact W]]. }
rewrite evaluate_eqn in Run;cbn [receipt_status evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Theorem budget_fields {F}(s t:state 64 F) buf hp st pad front guard g yes no ret logs:
mapped s ->heap_ptr_at s hp ->w2n buf<=w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")(buf+n2w 10)%w ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->
forall a,receipt_source front buf a ->memory t a=memory s a.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n heap_limit+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply frame_slot_offset;lia).
destruct(seq_return_after(receipt_status guard) _ _ _ _ (fun a b w E=>byte_flow_sound (receipt_status guard) eq_refl a b _ E) Run)as(u & Status & Tail).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Tail)as(v & Advance & Tail2).
destruct(status_frame s u guard p P Status)as(L & G & W).
assert(Pu:has_word u(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:has_word u(strlit "w")(n2w 1))by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(copy_width_effect "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:has_word v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply frame_slot_offset;lia).
assert(Sv:has_word v(strlit "start")(buf+n2w 1)%w)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(returning_sequence(width_call(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"]) _ _ _ _ eq_refl Tail2)as(x & Word & Tail3).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Tail3)as(y & Inc & Scope).
assert(Both:evaluate(emit_word(loc "cumulative_gas"),v)=(None,y))by(exact(join_normal_steps _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Status M).
destruct(word_emission_range v y p1 (loc "cumulative_gas")(proj1 Mv) V ltac:(lia) Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply frame_slot_offset;lia).
assert(Sy:has_word y(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite(framed_sound(strlit "start")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite Gy';exact H).
assert(Layout:keccak_scratch_layout y st pad front)by(unfold keccak_scratch_layout;rewrite Gy';exact S).
assert(Lv:has_word v(strlit "logs")logs)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:has_word y(strlit "logs")logs)by(unfold has_word;rewrite(framed_sound(strlit "logs")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,receipt_source front buf a ->memory y a=memory s a).
{ intros a (_&Free);unfold log_cell_free in Free;rewrite Area by lia;apply W;lia. }
destruct(log_layout_frame s y logs _ Data Keep)as(DataY&Eq).
pose proof(budget_bloom_scope y t hp buf _ st pad front g yes no ret logs (mapped_preserved _ _ _ _ Both Mv) Hy (proj2 Room) Layout Sy Py (proj1 Room) ltac:(lia) ltac:(lia) Ly DataY ltac:(lia) Scope)as Frame.
intros a Safe;rewrite(Frame a Safe);apply Keep;exact Safe.
Qed.
End QbD7.

Module QcZQ.
Import QaJa.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRx QarB QazN Qae Qaqa QsM QeE QbU QaG Qa1 Qag QmB.
Import QaTy Qj6 Qah Qie.
Import QaUt Qlo.
Import QarG QaPC.
Import QaRy QaxP Qbjn.
Import QbuY Qbp QnC.

Import QNW QbD7 Qauo Qayj QatC QaEH.

Theorem budget_receipt_frame {F}(s t:state 64 F) hp st pad front ret logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front hp) ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
forall addr,receipt_source front hp addr ->memory t addr=memory s addr.
Proof.
intros M H Fit S Logs Rows Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & mid & last & Args & Look & Bound & Alloc & ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _ (proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Bound M).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(function_body guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Le:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(log_layout_frame s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(logs_bound_return entry mid logs val Le (proj1(proj2(proj2 Re))) Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:has_word b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b receipt_alloc_size=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold receipt_alloc_size;cbn [eval OPT_MMAP loc];rewrite B;rewrite <-word_add_n2w;reflexivity. }
destruct(exact_allocate_binding b last (strlit "buf")receipt_alloc_size _ (receipt_budget s logs+400) hp ret Mb Hb Fit Small Sz Alloc)as(c & fin & Mc & Lc & Mcb & Hc & Room & Top & Body & Last & _ & Gc).
assert(Buf:has_word c(strlit "buf")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start & z & Read & Run1 & ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(increment_eval _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:has_word d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & Read & Run2 & ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(increment_eval _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w & z2 & _ & Fields & ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in * end.
assert(A:has_word head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:has_word head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(nonzero_receipt "succeeded")(nonzero_receipt "tx_type")typed_receipt_pair plain_receipt_pair,head)=(Some(panSem.Return ret),z2))in Fields.
assert(Lh:has_word head(strlit "logs")logs).
{ unfold head,d,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,receipt_source front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(log_layout_frame s head logs _ Rows Keep)as(Rh&Eqh).
pose proof(budget_fields head z2 hp _ st pad front _ _ _ _ ret logs Mc Hc ltac:(lia) Layout A P Lh Rh ltac:(lia) Fields)as Frame.
intros addr Safe;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr Safe);exact(Keep addr Safe).
Qed.
End QcZQ.

Module QbkV.
Import QaJa.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRx QarB QazN Qae Qaqa QsM QeE QbU QaG Qa1 Qag QmB.
Import QaTy Qj6 Qie.
Import QaUt Qlo.
Import QarG QaPC.
Import QaRy QaxP Qbjn.
Import QbuY Qbp QnC.

Import QNW QbD7 Qauo Qayj QatC QaEH.


Import QcZQ Qah.
Definition receipt_callee f:=List.existsb(fun g=>bool_decide(f=g))(List.map strlit ["add_to_bloom";"alloc";"encode_logs";"encode_receipt";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"logs_bloom";"logs_encoded_bound";"memcpy";"memzero";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_finish_list";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"trap_with"]).
Lemma receipt_callees_closed:
List.forallb (Qah.entry_ok (strlit "scratch_ptr") receipt_callee)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem receipt_scratch_frame {F}(s t:state 64 F) hp st pad front ret logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
w2n front<=w2n heap_limit ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front hp) ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit S Low L Rows Run;split.
- exact(run_keeps_key _ _ receipt_callees_closed (function_body guestFn_encode_receipt,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run).
- intros a Hi;apply(budget_receipt_frame s t hp st pad front ret logs M H Fit S L Rows Run a).
split;[lia|right;exact Hi].
Qed.
End QbkV.

Module QbkW.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap QLX Qkj QaG.

Import QwP QawE QbkV QatC Qauo.


Import QQo QKq Qbq Qbc Qay.
Definition before_receipt_name f:=outside_transaction f &&negb(bool_decide(f=strlit "encode_receipt")).
Definition logs_owner (p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "logs")
|_=>false end.
Definition logs_binding:prog 64:=Eval vm_compute in
match enclosing_on_spine logs_owner receipt_encoder_entry before_receipt_name receipt_prefix with
|Some q=>q|None=>Skip end.
Lemma logs_enclosed:
enclosing_on_spine logs_owner receipt_encoder_entry before_receipt_name receipt_prefix=Some logs_binding.
Proof. vm_compute;reflexivity. Qed.
Lemma receipt_family_excludes_encoder:
List.forallb(excluded_entry receipt_encoder_entry before_receipt_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst receipt_prefix logs_binding.
Theorem encoder_after_logs {F}(s en:state 64 F):
mapped s ->reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
exists u,caller_path logs_owner logs_binding u receipt_prefix s /\
reached logs_binding u(function_body guestFn_encode_receipt)en.
Proof.
intros M R;exact(enclosing_on_spine_sound _ _ _ receipt_family_excludes_encoder _ _ logs_enclosed
s en _ (proj1 M) R encoder_entry_marked).
Qed.
End QbkW.

Module QbwK.
Import alist.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap QLX Qkj QaG.

Import QwP QawE QbkV QatC Qauo.


Import QQo QKq Qbq Qbc Qay.

Import QbkW QlU.
Definition rc_owner (p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "encode_receipt")
|_=>false end.
Definition rc_site:prog 64:=Eval vm_compute in
match enclosing_on_spine rc_owner receipt_encoder_entry before_receipt_name logs_binding with
|Some q=>q|None=>Skip end.
Lemma rc_enclosed:
enclosing_on_spine rc_owner receipt_encoder_entry before_receipt_name logs_binding=Some rc_site.
Proof. vm_compute;reflexivity. Qed.

Definition rc_args:list(exp 64):=match rc_site with DecCall _ _ _ a _=>a|_=>[]end.
Definition rc_after:prog 64:=match rc_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma rc_shape:rc_site=DecCall(strlit "rc")(Comb[One;One])(strlit "encode_receipt")rc_args rc_after.
Proof. reflexivity. Qed.
Lemma rc_free:excludes_site receipt_encoder_entry before_receipt_name rc_after=true.
Proof. vm_compute;reflexivity. Qed.

Lemma no_inner_encoder {F}(s en:state 64 F):
code s=guest_table ->reached(function_body guestFn_encode_receipt)s(function_body guestFn_encode_receipt)en ->
s=en.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Rest)];[exact Eq|].
exfalso;pose proof(child_code _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site receipt_encoder_entry before_receipt_name q=true).
{ change(child_run (DecCall(strlit "bound")One(strlit "logs_encoded_bound")[Var Local(strlit "logs")]
(match function_body guestFn_encode_receipt with DecCall _ _ _ _ b=>b|_=>Skip end)) s q u)in Edge.
inversion Edge;subst.
- eapply(excluded_body _ _ receipt_family_excludes_encoder);[exact C|eassumption|reflexivity].
- vm_compute;reflexivity. }
pose proof(excluded_reach _ _ receipt_family_excludes_encoder _ _ _ _ Cu Ex Rest)as Bad.
rewrite encoder_entry_marked in Bad;discriminate.
Qed.

Lemma rc_call_origin {F}(s en:state 64 F):
code s=guest_table ->reached rc_site s(function_body guestFn_encode_receipt)en ->
exists ls rt,QJ.entry_call s(strlit "encode_receipt")rc_args(function_body guestFn_encode_receipt)ls rt /\
en=set_locals ls(dec_clock s).
Proof.
intros C At;rewrite rc_shape in At.
destruct(reach_first _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(child_code _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as (vs & A & L & _) end.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
eexists _,_;split;[eassumption|symmetry;apply no_inner_encoder;assumption].
- pose proof(excluded_reach _ _ receipt_family_excludes_encoder _ _ _ _ Cu rc_free Rest)as Bad.
rewrite encoder_entry_marked in Bad;discriminate.
Qed.

Theorem receipt_call_path {F}(s en:state 64 F):
mapped s ->reached receipt_prefix s(function_body guestFn_encode_receipt)en ->
exists u v ls rt,caller_path logs_owner logs_binding u receipt_prefix s /\
caller_path rc_owner rc_site v logs_binding u /\
QJ.entry_call v(strlit "encode_receipt")rc_args(function_body guestFn_encode_receipt)ls rt /\
en=set_locals ls(dec_clock v).
Proof.
intros M R;destruct(encoder_after_logs s en M R)as(u&U&Rest).
pose proof(path_code _ _ (proj1 M) _ _ (cut_path_reaches _ _ _ _ _ U))as Cu.
destruct(enclosing_on_spine_sound _ _ _ receipt_family_excludes_encoder _ _ rc_enclosed
u en _ Cu Rest encoder_entry_marked)as(v&V&Tail).
pose proof(path_code _ _ Cu _ _ (cut_path_reaches _ _ _ _ _ V))as Cv.
destruct(rc_call_origin v en Cv Tail)as(ls&rt&E&Eq).
exists u,v,ls,rt;auto.
Qed.

Lemma receipt_logs_argument {F}(s:state 64 F) logs ls rt:
code s=guest_table ->has_word s(strlit "logs")logs ->
QJ.entry_call s(strlit "encode_receipt")rc_args(function_body guestFn_encode_receipt)ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "logs")logs.
Proof.
intros C Logs (vs&Args&Look&_).
change(OPT_MMAP(eval s)[panLang.Load One(Op asm.Add[Var Local(strlit "tx");Const(n2w 0)]);
Var Local(strlit "succeeded");panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 16)]);Var Local(strlit "logs")]=Some vs)in Args.
cbn [OPT_MMAP]in Args;change(eval s(Var Local(strlit "logs"))=Some(ValWord logs))in Logs;rewrite Logs in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)in Args;[|discriminate Args]end.
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QbwK.

Module Qbtn.
Import alist.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap QLX Qkj QaG.

Import QwP QawE QbkV QatC Qauo.


Import QQo QKq Qbq Qbc Qay.

Import QbkW QlU.

Import QbQ QbwK QajX QatO Qjh.
Definition log_test:exp 64:=Cmp asm.Equal(Var Local(strlit "logs"))(Const(n2w 0)).
Definition empty_list:prog 64:=panLang.Call(Some(Some(Local,strlit "logs"),None))(strlit "lst_new")[Const(n2w 8);Const(n2w 1)].
Definition outcome_test:exp 64:=Cmp asm.NotEqual(panLang.Load One(Op asm.Add[Var Local(strlit "out");Const(n2w 32)]))(Const(n2w 0)).
Lemma logs_binding_shape:
logs_binding=Dec(strlit "logs")One(panLang.Load One(Op asm.Add[Var Local(strlit "out");Const(n2w 16)]))
(Seq(If log_test empty_list Skip)
(Dec(strlit "succeeded")One(Const(n2w 1))
(Seq(If outcome_test(Assign Local(strlit "succeeded")(Const(n2w 0)))Skip)rc_site))).
Proof. reflexivity. Qed.

Lemma nonzero_keeps_logs {F}(s t:state 64 F) logs:
has_word s(strlit "logs")logs ->logs<>n2w 0 ->
evaluate(If log_test empty_list Skip,s)=(None,t) ->s=t.
Proof.
intros L Nonzero Run.
assert(Ne:bool_decide(logs=n2w 0)=false)by(destruct(bool_decide(logs=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(G:eval s log_test=Some(ValWord(n2w 0)))by(unfold log_test;cbn [eval];rewrite L;cbn [ValWord asm.word_cmp];rewrite Ne;reflexivity).
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite G in Run.
change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;now injection Run.
Qed.

Lemma nonzero_logs_path {F}(s v:state 64 F) out logs:
has_word s(strlit "out")out ->gas_cell s out 16=panSem.Word logs ->logs<>n2w 0 ->
caller_path rc_owner rc_site v logs_binding s ->
has_word v(strlit "logs")logs /\ memory v=memory s /\globals v=globals s.
Proof.
intros Out Slot Nz Path;rewrite logs_binding_shape in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(x&Read&Next).
pose proof(QatO.loaded_word s _ _ _ _ (increment_eval s _ out (n2w 16) Out) Slot Read)as ->.
destruct(path_seq _ _ _ _ _ _ Next eq_refl)as(a&Test&R).
pose proof(nonzero_keeps_logs (set_var(strlit "logs")(ValWord logs)s) a logs ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Nz Test)as <-.
destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(y&Val&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&Status&Last).
pose proof(path_at _ _ _ _ Last eq_refl)as ->.
destruct(if_normal_side _ _ _ _ _ Status)as[Yes|No].
- destruct(assignment_state _ _ _ _ Yes)as(z&_&->).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|auto].
- rewrite evaluate_eqn in No;injection No as <-.
split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|auto].
Qed.
End Qbtn.

Module QaSa.
Import QaJa.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfi Qes.
Import QGn QUa.
Import Parameters.

Import Q8Y QaEh Q6p QaZ QGn QUa.
Import QaDK QaFv QgB.
Import QaB QaxP QaFw QaB3 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGI QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRx QarB QazN Qae Qaqa QsM QeE QbU QaG Qa1 Qag QmB.
Import QaTy Qj6 Qah Qie.
Import QaUt Qlo.
Import QarG QaPC.
Import QaRy QaxP Qbjn.
Import QbuY Qbp QnC.

Import QNW QbD7 Qauo Qayj QatC QaEH.


Import QaoM QbE QY Qfu Qaq QtK.


 
Definition receipt_descriptor {F}(s:state 64 F) logs (a:word 64):=
a=(logs+n2w 0)%w \/a=(logs+n2w 8)%w \/
exists i,i<log_count_at s logs /\
let data:=log_data_at s logs in let row:=log_record_at s data i in
a=(data+n2w(i*8))%w \/a=(row+n2w 16)%w \/a=(row+n2w 32)%w.

Lemma log_layout_weaken {F}(s:state 64 F) logs safe (next:word 64->Prop):
log_layout s logs safe ->(forall a,receipt_descriptor s logs a ->safe a ->next a) ->
log_layout s logs next.
Proof.
intros (D&C&Limits&Rows) Step.
split;[apply Step;[left;reflexivity|exact D]|].
split;[apply Step;[right;left;reflexivity|exact C]|].
split;[exact Limits|].
intros i L;specialize(Rows i L);cbn zeta in *.
split;[|split];apply Step;[right;right;exists i;auto|tauto|right;right;exists i;auto|tauto|right;right;exists i;auto|tauto].
Qed.

Theorem descriptor_frame {F}(s t:state 64 F) logs front hp top:
log_layout s logs(receipt_source front hp) ->w2n hp<=w2n top ->
(forall a,receipt_descriptor s logs a ->memory t a=memory s a) ->
log_layout t logs(receipt_source front top) /\receipt_budget t logs=receipt_budget s logs.
Proof.
intros Layout Grow Keep.
assert (Both:log_layout s logs(fun a=>receipt_descriptor s logs a /\receipt_source front top a)).
{ apply(log_layout_weaken s logs _ _ Layout);intros a D (Low&Free);split;[exact D|].
unfold receipt_source,log_cell_free in *;lia. }
destruct(log_layout_frame s t logs _ Both (fun a K=>Keep a(proj1 K)))as(Next&Eq).
split;[apply(log_layout_weaken t logs _ _ Next);intros a _ K;exact(proj2 K)|exact Eq].
Qed.
End QaSa.

Module Qba6.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qay Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap QLX Qkj QaG.

Import QwP QawE QbkV QatC Qauo.

Definition receipt_log_inputs {F}(en:state 64 F):=
forall hp,heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
exists logs,has_word en(strlit "logs")logs /\log_layout en logs(receipt_source sponge_frontier hp).
End Qba6.

Module QbID.
Import alist.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap QLX Qkj QaG.

Import QwP QawE QbkV QatC Qauo.


Import QQo QKq Qbq Qbc Qay.

Import QbkW QlU.

Import QbQ QbwK QajX QatO Qjh.

Import Qbtn QaSa Qba6 Qayj.

Definition logs_reach_binding {F}(s:state 64 F) out logs (base:word 64):=
forall u,caller_path logs_owner logs_binding u receipt_prefix s ->
has_word u(strlit "out")out /\gas_cell u out 16=panSem.Word logs /\
(exists hp,heap_ptr_at u hp /\w2n base<=w2n hp<=w2n heap_limit) /\
forall a,receipt_descriptor s logs a ->memory u a=memory s a.

Theorem published_log_scratch {F}(s:state 64 F) out logs base:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
logs<>n2w 0 ->log_layout s logs(receipt_source sponge_frontier base) ->
logs_reach_binding s out logs base ->
forall en rv t,reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory en a.
Proof.
intros M Layout Nz Data Carry en rv t At Run.
pose proof(encoder_entry_layout s M en At Layout)as Actual.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(receipt_call_path s en M At)as(u&v&ls&rt&U&V&Enter&Eq).
destruct(Carry u U)as(Out&Slot&(hp&Hp&Low&Hi)&Keep).
destruct(nonzero_logs_path u v out logs Out Slot Nz V)as(L&Mem&G).
pose proof(path_code _ _ (proj1 M) _ _ (cut_path_reaches _ _ _ _ _ U))as Cu.
pose proof(path_code _ _ Cu _ _ (cut_path_reaches _ _ _ _ _ V))as Cv.
assert(Le:has_word en(strlit "logs")logs)by(rewrite Eq;exact(receipt_logs_argument v logs ls rt Cv L Enter)).
assert(He:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite Eq;change(heap_ptr_at v hp);unfold heap_ptr_at;rewrite G;exact Hp).
assert(Ke:forall a,receipt_descriptor s logs a ->memory en a=memory s a).
{ intros a In;rewrite Eq;change(memory v a=memory s a);rewrite Mem;exact(Keep a In). }
destruct(descriptor_frame s en logs _ _ hp Data Low Ke)as(Rows&_).
assert(Small:w2n sponge_frontier<=w2n heap_limit)by(vm_compute;discriminate).
exact(receipt_scratch_frame en t hp _ _ _ rv logs Me He Hi Actual Small Le Rows Run).
Qed.
End QbID.

Module Qbqm.
Import alist.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap QLX Qkj QaG.

Import QwP QawE QbkV QatC Qauo.


Import QQo QKq Qbq Qbc Qay.

Import QbkW QlU.

Import QbQ QbwK QajX QatO Qjh.

Import Qbtn QaSa Qba6 Qayj.


Import QbID QaM.
Fixpoint preserves_to (mark:prog 64->bool) k p:bool:=
if mark p then true else match p with
|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(k=name)) && preserves_to mark k q
|Seq a b=>framed k a && preserves_to mark k b
|_=>false end.
Lemma path_local {F} mark target(t:state 64 F) p s k:
caller_path mark target t p s ->preserves_to mark k p=true ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Path;induction Path as[Hit|name sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|name sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];[reflexivity|..];
cbn[preserves_to];rewrite Off;intros Test;apply Bool.andb_true_iff in Test as(First & Rest);rewrite(IH Rest).
- exact(unshadowed [k] name st st v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity) k (or_introl eq_refl)).
- exact(framed_sound k a First st mid None Step Logic.I).
- exact(unshadowed [k] name st mid v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity) k (or_introl eq_refl)).
Qed.

Lemma before_logs_checks:
preserves_to logs_owner (strlit "out") receipt_prefix=true /\
List.forallb(excluded_entry logs_owner Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition log_packet_cells {F}(s:state 64 F) out logs (a:word 64):=
a=(out+n2w 16)%w \/receipt_descriptor s logs a.
End Qbqm.

Module QbSA.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qag Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qay Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap QLX Qkj QaG.
Import QaBD QawE Qcp Qbp Qqq Q4c Qb8N Qbt QeX Quk QaC Qaj QgY QwE.

Import Qac QwP QbkW Qbqm Qxi QaBE.
Definition before_log_leaf p:=counter_store p || arithmetic_read_only receipt_reader p.
Definition before_log_callee f:=receipt_reader f ||receipt_division f ||bool_decide(f=strlit "create_ether").
Lemma before_log_pieces:List.forallb(piece_ok before_log_leaf before_log_callee)(spine_pieces logs_owner receipt_prefix)=true.
Proof. vm_compute;reflexivity. Qed.

Section Before.
Context {F:Type}(s:state 64 F)(bo a:word 64).
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Apart:forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w.
Definition cell_same (u:state 64 F):=memory u a=memory s a.
Lemma log_cell_same(x y:state 64 F):memory_globals y=memory_globals x ->cell_same x ->cell_same y.
Proof. intros Eq;unfold cell_same;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma log_counter_leaf p:counter_store p=true ->preserves_phrase receipt_prefix s cell_same p.
Proof.
intros K u r v At Live W _.
destruct(counter_shape p K)as(n & o0 & l0 & -> & In).
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked)))) At))as Name.
rewrite Bo in Name.
unfold cell_same in *;rewrite <-Live.
pose proof(gas_address_eval u (strlit "bo") bo n Name) as A;unfold gas_addr in A.
set(e:=Op o0 l0:exp 64)in *.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;injection W as _ <-;reflexivity. }
destruct(op_returns_word u _ _ _ V)as[w ->].
destruct r as [res|].
- rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;cbn [ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V W)as(_ & _ & Keep);apply Keep.
exact(Apart n In).
Qed.
Lemma log_division_invocation p f args:receipt_division f=true ->preserves_invocation receipt_prefix s cell_same p f args.
Proof.
intros Div;unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(path_code _ _ (proj1 M) _ _ At)as Cu.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in *.
unfold cell_same in *;rewrite <-Live.
refine(run_memory_cell b entry _ Cu _ (b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter) r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st |- _=>pose proof(excluded_reach _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.

Theorem before_log_word:
(forall p args,List.In p(spine_sites before_log_leaf logs_owner receipt_prefix) ->
calls_here p(strlit "create_ether")args ->
preserves_invocation receipt_prefix s cell_same p(strlit "create_ether")args) ->
forall u,caller_path logs_owner logs_binding u receipt_prefix s ->memory u a=memory s a.
Proof.
intros Create u Path.
assert(Frame:forall x y,state_frame y=state_frame x ->cell_same x ->cell_same y).
{ intros x y Eq;unfold cell_same;rewrite(f_equal(@memory _ _)Eq:memory y=memory x);auto. }
refine(Qxi.path_preserves receipt_prefix s cell_same Frame logs_owner logs_binding u _ _ Path (reached_root _ _) _ eq_refl).
refine(spine_check_sound _ _ _ log_cell_same _ _ _ _ before_log_pieces _ _).
- intros p In Leaf;unfold before_log_leaf in Leaf;destruct(counter_store p)eqn:K;[exact(log_counter_leaf p K)|].
cbn[orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(arithmetic_read_only_sound _ receipt_read_env p Leaf w v r (path_code _ _ (proj1 M) _ _ Aw) Ev)as Data.
exact(log_cell_same w v Data Live).
- intros p f args In Allow Here;unfold before_log_callee in Allow.
destruct(receipt_reader f)eqn:R.
{ intros w b ls rt r v Aw Live (vs & A & L & Tick) Ev Good.
pose proof(path_code _ _ (proj1 M) _ _ Aw)as Cw;rewrite Cw in L.
pose proof(receipt_read_env f R vs b ls rt L (set_locals ls(dec_clock w)) v r Cw Ev)as Data.
exact(log_cell_same _ v Data Live). }
destruct(receipt_division f)eqn:Dv;[exact(log_division_invocation p f args Dv)|].
cbn[orb]in Allow;apply bool_decide_spec in Allow;subst f;exact(Create p args In Here).
Qed.
End Before.
End QbSA.

Module QbYh.
Import alist.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap Qkj QaG.

Import QwP QawE QbkV QatC Qauo.


Import QQo Qbq Qbc Qay.

Import QbkW QlU.

Import QbQ QbwK QajX QatO Qjh.

Import Qbtn QwE QKq QTd QIq QRo QJP QLX.
Definition rows_site:=Seq raw_log_loop after_receipt_rows.
Lemma rows_checks:
List.forallb(excluded_entry raw_loop_parent outside_transaction)(functions guestAst)=true /\
enclosing_on_spine logs_owner raw_loop_parent outside_transaction receipt_prefix=Some logs_binding /\
enclosing_on_spine rc_owner raw_loop_parent outside_transaction logs_binding=Some rc_site /\
checked_spine raw_loop_parent outside_transaction rc_site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem rows_call_path {F}(s z:state 64 F):
mapped s ->reached receipt_prefix s rows_site z ->
exists u v,caller_path logs_owner logs_binding u receipt_prefix s /\
caller_path rc_owner rc_site v logs_binding u /\
caller_path raw_loop_parent rows_site z rc_site v.
Proof.
intros M R;destruct rows_checks as(Closed&Outer&Inner&Spine).
destruct(enclosing_on_spine_sound _ _ _ Closed _ _ Outer s z _ (proj1 M) R eq_refl)as(u&U&Rest).
pose proof(path_code _ _ (proj1 M) _ _ (cut_path_reaches _ _ _ _ _ U))as Cu.
destruct(enclosing_on_spine_sound _ _ _ Closed _ _ Inner u z _ Cu Rest eq_refl)as(v&V&Tail).
pose proof(path_code _ _ Cu _ _ (cut_path_reaches _ _ _ _ _ V))as Cv.
exists u,v;split;[exact U|split;[exact V|exact(spine_caller_path _ _ Closed _ Spine v z _ Cv Tail eq_refl)]].
Qed.

Definition receipt_stores (tail:prog 64):=Seq(Store(receipt_field_address false)(receipt_field_source false))
(Seq(Store(receipt_field_address true)(receipt_field_source true))tail).
Definition load_log_count:prog 64:=Dec(strlit "nl")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 8)]))
(Dec(strlit "lp")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 0)]))(Seq zero_log_index rows_site)).
Lemma rc_after_shape:rc_after=receipt_stores load_log_count.
Proof. reflexivity. Qed.
End QbYh.

Module Qb5H.
Import alist.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap Qkj QaG.

Import QwP QawE QbkV QatC Qauo.


Import QQo Qbq Qbc Qay.

Import QbkW QlU.

Import QbQ QbwK QajX QatO Qjh.

Import Qbtn QwE QKq QTd QIq QRo QJP QLX.

Import QbYh Qayj QbE Qn5.
Lemma loaded_log_count {F}(s z:state 64 F) logs c:
has_word s(strlit "logs")logs ->caller_path raw_loop_parent rows_site z load_log_count s ->
has_word z(strlit "nl")c ->w2n c=log_count_at s logs.
Proof.
intros L Path Nl;unfold load_log_count in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(n&Read&R).
pose proof(QatO.loaded_word _ _ _ _ _ (increment_eval s _ _ (n2w 8) L)(QbE.loaded_word _ _) Read)as ->.
destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(lp&_&Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(b&Zero&Last).
pose proof(path_at _ _ _ _ Last eq_refl)as ->.
destruct(assignment_state _ _ _ _ Zero)as(w&_&->).
unfold has_word in Nl;cbn [set_var set_locals locals]in Nl;rewrite !FLOOKUP_UPDATE in Nl.
injection Nl as <-;reflexivity.
Qed.

Definition receipt_slots_below {F}(s:state 64 F):=
forall high u dst,reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
eval u (receipt_field_address high)=Some(ValWord dst) ->w2n dst<w2n heap_limit.

Lemma slot_store_preserves_count {F}(s u v:state 64 F) high logs:
code s=guest_table ->receipt_slots_below s ->w2n heap_limit<=w2n(logs+n2w 8)%w ->
reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
evaluate(Store(receipt_field_address high)(receipt_field_source high),u)=(None,v) ->
locals v=locals u /\log_count_at v logs=log_count_at u logs.
Proof.
intros C Slots High At E.
destruct(store_eval_frame _ _ _ _ E)as(L&_&_&K);split;[exact L|].
unfold log_count_at,load_table;rewrite K;[reflexivity|].
intros dst val Ad V.
destruct(field_store_typed s u _ _ _ C At ltac:(destruct high;reflexivity) V)as(w&->).
split;[intro Eq;pose proof(Slots high u dst At Ad)as Below;subst dst;exact(N.lt_irrefl _ (N.le_lt_trans _ _ _ High Below))|exact I].
Qed.
End Qb5H.

Module QcZR.
Import alist.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap Qkj QaG.

Import QwP QawE QbkV QatC Qauo.


Import QQo Qbq Qbc Qay.

Import QbkW QlU.

Import QbQ QbwK QajX QatO Qjh.

Import Qbtn QwE QKq QTd QIq QRo QJP QLX.

Import QbYh Qayj QbE Qn5.

Import Qb5H QbID QaSa QaoM.
Lemma enter_rc {F}(v z:state 64 F):
code v=guest_table ->caller_path raw_loop_parent rows_site z rc_site v ->
exists ls rt rv t,QJ.entry_call v(strlit "encode_receipt")rc_args(function_body guestFn_encode_receipt)ls rt /\
evaluate(function_body guestFn_encode_receipt,set_locals ls(dec_clock v))=(Some(panSem.Return rv),t) /\
shape_of rv=Comb[One;One] /\shape_of rv=rt /\
caller_path raw_loop_parent rows_site z (receipt_stores load_log_count)
(set_var(strlit "rc")rv(set_locals(locals v)t)).
Proof.
intros C Path;rewrite rc_shape,rc_after_shape in Path.
inversion Path;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs&A&Look&_) end.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,_,_,_;split;[eassumption|split;[eassumption|split;[assumption|split;[reflexivity|assumption]]]].
Qed.

Lemma rows_after_rc {F}(s x z:state 64 F) logs c:
code s=guest_table ->receipt_slots_below s ->w2n heap_limit<=w2n(logs+n2w 8)%w ->
reached receipt_prefix s (receipt_stores load_log_count)x ->
caller_path raw_loop_parent rows_site z (receipt_stores load_log_count)x ->
has_word x(strlit "logs")logs ->has_word z(strlit "nl")c ->w2n c=log_count_at x logs.
Proof.
intros C Slots High At Path L Nl;unfold receipt_stores in Path,At.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(a&A&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&B&Rest).
destruct(slot_store_preserves_count s x a false logs C Slots High
(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) A)as(La&Ca).
pose proof(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A))as Next.
destruct(slot_store_preserves_count s a b true logs C Slots High
(reached_child _ _ _ _ _ _ Next (seq_left_run _ _ _)) B)as(Lb&Cb).
rewrite <-Ca,<-Cb;apply(loaded_log_count b z logs c);[unfold has_word;rewrite Lb,La;exact L|exact Rest|exact Nl].
Qed.
End QcZR.

Module QcZS.
Import alist.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap Qkj QaG.

Import QwP QawE QbkV QatC Qauo.


Import QQo Qbq Qbc Qay.

Import QbkW QlU.

Import QbQ QbwK QajX QatO Qjh.

Import Qbtn QwE QKq QTd QIq QRo QJP QLX.

Import QbYh Qayj QbE Qn5.

Import Qb5H QbID QaSa QaoM.

Import Qaa QcZR.
Theorem published_log_count {F}(s:state 64 F) out logs base:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
logs<>n2w 0 ->log_layout s logs(receipt_source sponge_frontier base) ->
logs_reach_binding s out logs base ->
receipt_slots_below s ->w2n heap_limit<=w2n(logs+n2w 8)%w ->
forall z c,reached receipt_prefix s rows_site z ->has_word z(strlit "nl")c ->8*w2n c<dimword 64.
Proof.
intros M Layout Nz Data Carry Slots High z c At Nl.
destruct(rows_call_path s z M At)as(u&v&U&V&Path).
destruct(Carry u U)as(Out&Slot&Hp&Keep).
destruct(nonzero_logs_path u v out logs Out Slot Nz V)as(L&Mem&G).
pose proof(reached_trans _ _ _ _ _ _ (cut_path_reaches _ _ _ _ _ U)(cut_path_reaches _ _ _ _ _ V))as Rc.
pose proof(path_code _ _ (proj1 M) _ _ Rc)as Cv.
destruct(enter_rc v z Cv Path)as(ls&rt&rv&t&Enter&Run&Shape&Result&Post).
rewrite rc_shape,rc_after_shape in Rc.
set(en:=set_locals ls(dec_clock v))in *.
assert(Re:reached receipt_prefix s(function_body guestFn_encode_receipt)en).
{ eapply reached_child;[exact Rc|eapply bound_run;exact Enter]. }
set(x:=set_var(strlit "rc")rv(set_locals(locals v)t))in *.
assert(Rx:reached receipt_prefix s(receipt_stores load_log_count)x).
{ eapply reached_child;[exact Rc|eapply continuation_run;[exact Enter|exact Run|exact Shape|exact Result]]. }
assert(Lx:has_word x(strlit "logs")logs)by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
rewrite(rows_after_rc s x z logs c (proj1 M) Slots High Rx Post Lx Nl).
assert(Ct:log_count_at x logs=log_count_at s logs).
{ pose proof(proj2(published_log_scratch s out logs base M Layout Nz Data Carry en rv t Re Run) _ High)as W.
change(memory t(logs+n2w 8)%w=memory v(logs+n2w 8)%w)in W.
rewrite Mem,Keep in W by(right;left;reflexivity).
change(log_count_at t logs=log_count_at s logs);unfold log_count_at,load_table;rewrite W;reflexivity. }
rewrite Ct;destruct Data as(_&_&(Bound&_)&_).
assert(Lim:8*4294967296<dimword 64)by(vm_compute;reflexivity);lia.
Qed.
End QcZS.

Module QbNe.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qag Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qay Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap QLX Qkj QaG.
Import QaBD QawE Qcp Qbp Qqq Q4c Qb8N Qbt QeX Quk QaC Qaj QgY QwE.

Import Qac QwP QbkW Qbqm Qxi QaBE.

Import QbSA QbID QcZS Qb5H QbYh QaSa Qauo QatC QlU.

Definition credit_keeps_logs {F}(s:state 64 F) out logs:=
forall p args,List.In p(spine_sites before_log_leaf logs_owner receipt_prefix) ->
calls_here p(strlit "create_ether")args ->
forall a,log_packet_cells s out logs a ->
preserves_invocation receipt_prefix s (cell_same s a) p(strlit "create_ether")args.

Theorem logs_binding_from_credits {F}(s:state 64 F) bo out logs base:
mapped s ->has_word s(strlit "out")out ->gas_cell s out 16=panSem.Word logs ->
pointer_property(above_floor(w2n base))s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
(forall a,log_packet_cells s out logs a ->forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w) ->
credit_keeps_logs s out logs ->logs_reach_binding s out logs base.
Proof.
intros M Out Slot Floor Bo Apart Credits u Path.
assert(Keep:forall a,log_packet_cells s out logs a ->memory u a=memory s a).
{ intros a In;refine(before_log_word s bo a M Bo (Apart a In) _ u Path).
intros p args Site Here;exact(Credits p args Site Here a In). }
split;[unfold has_word;rewrite(path_local _ _ _ _ _ _ Path (proj1 before_logs_checks));exact Out|].
split;[unfold gas_cell;rewrite Keep by(now left);exact Slot|].
split;[|intros a D;apply Keep;right;exact D].
exact(observed_output_floor logs_owner receipt_prefix s u logs_binding _ (proj2 before_logs_checks)
(proj1 M) receipt_heap_track Floor (cut_path_reaches _ _ _ _ _ Path) eq_refl).
Qed.
End QbNe.

Module QcZT.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qay Qbb QbA QaV.
Import words.
Import Qch Qdx Qce.
Import Qbh QbF Qbr QaV.
Import Qga Qdy Qai QiQ Qih Qal4 Qax Qae QQ QcK Qcl Qa5 Qay Qan QaY Qab Qbq QaP Qbc QiC QgZ Qti Qfu Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QL7 QkI QwU Qcp QaC QY Qaj QaM QaB Qah Qba.
Import QCB QKl QTH QLX QwE Qi4 QcL Qc8 Qaa.
Local Opaque guestAst guest_table message_wrapper message_continuation.
Import QaWX Qail QKl QAd QoI Qaqd QFl QtB QwP Qor Qga QZ Qbt Qcl.
Local Opaque guestAst guest_table message_wrapper message_continuation.
Import Qap Qae QZ QAd QazA Qb5H.
Theorem slots_below_from_room {F}(s:state 64 F) bo arr out j:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
has_word s(strlit "index")(n2w j) ->gas_cell s bo 32=panSem.Word arr ->
w2n sponge_frontier<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+16*(j+1)+16<=w2n out ->
pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
(forall p args,calls_here p (strlit "create_ether") args ->preserves_invocation receipt_prefix s (field_word bo arr) p (strlit "create_ether") args) ->
receipt_slots_below s.
Proof.
intros M Bo Id Init Front Above Room Floor Sponge Create high u dst At D.
pose proof(proj1 M)as C.
assert(Iw:has_word u(strlit "index")(n2w j))by(unfold has_word;rewrite(reached_receipt_index high s u C At);exact Id).
pose proof(field_destinations_from_room s bo arr out j (j+1) C Bo Id ltac:(lia) Above Room)as Dest.
assert(Fit:w2n out+96<=w2n heap_limit)by(destruct Floor as(hp&_&Lo&Hi);lia).
pose proof(w2n_lt heap_limit)as Top.
pose proof(field_word_to_store s bo arr out M Bo ltac:(lia) ltac:(lia) Floor Sponge Front Create Dest high u At Init)as Keep.
destruct(receipt_field_value high u j dst Iw D)as(b & p & Bu & Read & ->).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C receipt_keeps_block_name At)),Bo in Bu.
injection Bu as <-;unfold gas_cell in Read;unfold field_word in Keep;rewrite Keep in Read;injection Read as <-.
destruct high;rewrite frame_slot_offset by lia;lia.
Qed.
End QcZT.

Module Qb5I.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qag Qan QbC Qbo QbG.
Import Qi4 Qbh Qao Qea QhT.
Import Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv QcP Qa8 Qaf.
Import Qay Qch Qce Qne Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgh Qalx.
Import QAd QNW QIZ Qie Qah QbU Qap QLX Qkj QaG.
Import QaBD QawE Qcp Qbp Qqq Q4c Qb8N Qbt QeX Quk QaC Qaj QgY QwE.

Import Qac QwP QbkW Qbqm Qxi QaBE.

Import QbSA QbID QcZS Qb5H QbYh QaSa Qauo QatC QlU.


Import QbNe QcZT.
Theorem nonzero_scan_inputs {F}(s:state 64 F) bo arr out logs hp j:
mapped s ->has_word s(strlit "out")out ->gas_cell s out 16=panSem.Word logs ->
logs<>n2w 0 ->w2n heap_limit<=w2n(logs+n2w 8)%w ->
heap_ptr_at s hp ->w2n out+96<=w2n hp<=w2n heap_limit ->
receipt_sponge s out ->log_layout s logs(receipt_source sponge_frontier hp) ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
has_word s(strlit "index")(n2w j) ->gas_cell s bo 32=panSem.Word arr ->
w2n sponge_frontier<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+16*(j+1)+16<=w2n out ->
(forall a,log_packet_cells s out logs a ->forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w) ->
credit_keeps_logs s out logs ->
(forall p args,calls_here p (strlit "create_ether") args ->preserves_invocation receipt_prefix s (field_word bo arr) p (strlit "create_ether") args) ->
(forall en rv t,reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory en a) /\
(forall z c,reached receipt_prefix s rows_site z ->has_word z(strlit "nl")c ->8*w2n c<dimword 64).
Proof.
intros M Out Slot Nz High H Fit Sponge Data Bo Id Cell Front Above Room Apart Credits Create.
assert(Floor:pointer_property(above_floor(w2n out+96))s)by(exists hp;auto).
assert(Top:pointer_property(above_floor(w2n hp))s)by(exists hp;split;[exact H|lia]).
pose proof(logs_binding_from_credits s bo out logs hp M Out Slot Top Bo Apart Credits)as Carry.
pose proof(slots_below_from_room s bo arr out j M Bo Id Cell Front Above Room Floor Sponge Create)as Slots.
split;[exact(published_log_scratch s out logs hp M (proj2 Sponge) Nz Data Carry)|
exact(published_log_count s out logs hp M (proj2 Sponge) Nz Data Carry Slots High)].
Qed.
End Qb5I.

Module Qaqo.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qao Qbo Qan QLX Qgh QgV Qcx QbR Qga Qbq Qbc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6.
Import QcK QaC Qac QaI Qay QwP QRo QIq QJP QKq QFl QazA QRN QQo QRm.
Import QdR QbU Qaj QTH QwE QUm QNW Qqq QaL QlU Qcl.
Import Q8q QaoL Qbew.

Import Qb5I QAd QatC Qauo Qa4 QIZ Q4c Qbqm QbNe QbSA Qbt Qan.
Definition create_marker(p:prog 64):=match p with
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "create_ether")|_=>false end.
Definition early_effect f args:=before_effect f args && negb(is_allocator f).
Example create_walk:
forallb(excluded_entry create_marker late)(functions guestAst)=true /\
walk before_locals create_marker late (fun _=>false) credit_cut early_effect (fun _ _=>false) receipt_prefix=true.
Proof. vm_compute;split;reflexivity. Qed.
Example division_scratch:forallb(Qah.entry_ok(strlit "scratch_ptr")division_routines)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Before.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Variables (be0 rcs skey fee:word 64)(j:N).
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Hypothesis Free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Hypothesis Facts:before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j.
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->
has_word(set_locals ls(dec_clock u))(strlit "addr")key ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.

Definition credit_live(u:S):=Before u /\held caller u.
Lemma credit_same (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k before_locals ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->credit_live s ->credit_live t.
Proof.
intros G D B K (Inv&Held);split.
- exact(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t G D B K Inv).
- exact(held_data caller s t G Held).
Qed.
Lemma credit_live_effects p u f args b ls rt v t:early_effect f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->credit_live u ->QJ.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->credit_live(set_locals(locals u)t).
Proof.
intros Good Here At (Inv & Hk) Enter Run;unfold early_effect in Good;apply andb_true_iff in Good as(Good & No);split.
{ exact(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scratch Query be0 rcs skey fee j Free Facts
p u f args b ls rt v t Good Here At Inv Enter Run). }
refine(held_data caller t(set_locals(locals u)t)eq_refl(held_trans caller u t Hk _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M;unfold before_effect in Good.
destruct(carry_heap O ws item bs pl rows n bo arr tx log buf msg fence first _ caller u(proj1 Inv))as(hp & H & Al & Lim).
destruct(bool_decide(f=strlit "create_ether"))eqn:Create.
- destruct(sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts p u f args b ls rt Create Good At Inv Enter)as(P & key & K & A).
assert(Writer:account_writer f args=true)by(unfold account_writer;rewrite Create;reflexivity).
exact(Writers p u f args b ls rt key v t Writer Here At Enter P K A Run).
- destruct(receipt_reader f)eqn:Reader.
{ destruct Enter as(vs & A & Look & Tick);rewrite(proj1 M)in Look.
exact(held_data u u t(receipt_read_env f Reader vs b ls rt Look(set_locals ls(dec_clock u))t _(proj1 M)Run)(held_refl u)). }
destruct(receipt_division f)eqn:Div.
{ unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ (proj1 M) Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock u))in *;split.
- exact(run_keeps_key(strlit "scratch_ptr")division_routines division_scratch(b,en)(proj1 M)(allowed_callee(strlit "scratch_ptr")division_routines division_scratch u _ _ _ _ _ (proj1 M) Enter eq_refl)_ t Run).
- intros a _;refine(run_memory_cell b en a (proj1 M) _ (b,en)(reached_root _ _)(checked_callee u _ _ _ _ _ (proj1 M) Enter) _ t Run).
split;intros;exfalso;match goal with R:reached b en ?q ?st |- _=>
pose proof(excluded_reach _ _ division_has_no_guest_stores b en q st (proj1 M) Ex R)as Bad;discriminate Bad end. }

change(is_allocator f=true)in Good;rewrite Good in No;discriminate.
Qed.
Theorem credit_sites cut:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
forall q u,reached receipt_prefix caller q u ->create_marker q=true ->credit_live u /\credit_cut q=true.
Proof.
intros P Run q u At0 Mark0.
destruct create_walk as(Closed & Walk).
refine(walk_sound before_locals create_marker late (fun _=>false) credit_cut early_effect(fun _ _=>false)
receipt_prefix caller credit_live (fun q u=>credit_live u /\credit_cut q=true)
(proj1(path_mapped _ _ _ _ M0 Root))Closed credit_same _ credit_live_effects _ _ receipt_prefix Walk caller q u
(reached_root _ _)(none_unstopped _ _ _ Run)
(conj(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P)(held_refl caller))At0 Mark0).
- intros p s t Bad;discriminate Bad.
- intros p u0 f args b ls rt v z Bad;discriminate Bad.
- intros p s Cut At Calm Inv q0 t0 In0 Mark;pose proof Cut as Cut0.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M.
assert(Shape:exists k f0 args0,p=panLang.Call k f0 args0)by(destruct p;try discriminate Cut;do 3 eexists;reflexivity).
destruct Shape as(k & f0 & args0 & ->).
destruct k as[[[?|][?|]]|];try discriminate Cut;cbn[credit_cut]in Cut;apply andb_true_iff in Cut as(Name0 & Good).
assert(Here:q0=panLang.Call(Some(None,None))f0 args0 /\t0=s).
{ destruct(reach_first _ _ _ _ In0)as[(E & F)|(x & w & Edge & Next)];[auto|exfalso].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body create_marker late Closed _ _ _ _ _ _(proj1 M)E ltac:(apply bool_decide_spec in Name0;subst f0;vm_compute;reflexivity))as Quiet end.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M:code(set_locals _(dec_clock s))=guest_table)Quiet Next);congruence. }

destruct Here as(-> & ->);exact(conj Inv Cut0).
Qed.

Definition credit_address a:=steady O bs log(before_writes bo rcs j)a \/held_word caller a.
Lemma credit_value u a:credit_live u ->credit_address a ->memory u a=memory caller a.
Proof.
intros ((C & _) & Hk)[Steady|Hi].
- exact(proj2(proj2 C)a Steady).
- exact(proj2 Hk a Hi).
Qed.

Lemma credit_memory cut:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
forall p args,calls_here p(strlit "create_ether")args ->
forall a,credit_address a ->forall u b ls rt r t,reached receipt_prefix caller p u ->
QJ.entry_call u(strlit "create_ether")args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->memory t a=memory u a.
Proof.
intros P Run p args Here a Addr u b ls rt r t At Enter E Finish.
assert(Mark:create_marker p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(credit_sites cut P Run p u At Mark)as(Inv & Cut).
assert(Effect:early_effect(strlit "create_ether")args=true).
{ destruct p;try discriminate Cut;destruct Here as[-> ->].
match type of Cut with credit_cut(panLang.Call ?k _ _)=_=>destruct k as[[[?|][?|]]|];try discriminate Cut end.
change(true && sender_args args=true)in Cut;cbn in Cut.
change(sender_args args && true=true);rewrite Cut;reflexivity. }
destruct r as [[| | | |rv|tag err|ev]|];try contradiction.
- pose proof(credit_live_effects p u(strlit "create_ether")args b ls rt rv t Effect Here At Inv Enter E)as After.
exact(eq_trans(credit_value _ a After Addr)(eq_sym(credit_value _ a Inv Addr))).
- change(tag=strlit "EvmErr")in Finish;subst tag.
destruct checked_receipt_family as(Closed & Roots).
pose proof(proj1(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At))as Cu.
pose proof(excluded_body _ _ Closed u(strlit "create_ether")args b ls rt Cu Enter eq_refl)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock u)) Cu Good err t E).
Qed.

Theorem credit_frames cut out logs:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
(forall a,log_packet_cells caller out logs a ->credit_address a) ->
credit_keeps_logs caller out logs /\
forall p args,calls_here p(strlit "create_ether")args ->
preserves_invocation receipt_prefix caller (field_word bo rcs) p(strlit "create_ether")args.
Proof.
intros P Run Cells;split.
- intros p args _ Here a In u b ls rt r t At Same Enter E Finish.
unfold cell_same in *;rewrite (credit_memory cut P Run p args Here a (Cells a In) u b ls rt r t At Enter E Finish);exact Same.
- intros p args Here u b ls rt r t At Same Enter E Finish.
destruct Facts as(_ & _ & _ & _ & (_ & Steady) & _).
unfold field_word in *;rewrite (credit_memory cut P Run p args Here _ (or_introl Steady) u b ls rt r t At Enter E Finish);exact Same.
Qed.

 
Theorem credit_scan cut out logs hp:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
has_word caller(strlit "out")out ->gas_cell caller out 16=panSem.Word logs ->
logs<>n2w 0 ->w2n heap_limit<=w2n(logs+n2w 8)%w ->
heap_ptr_at caller hp ->w2n out+96<=w2n hp<=w2n heap_limit ->
receipt_sponge caller out ->log_layout caller logs(receipt_source sponge_frontier hp) ->
w2n sponge_frontier<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*(j+1)+16<=w2n out ->
(forall a,log_packet_cells caller out logs a ->credit_address a) ->
(forall en rv t,reached receipt_prefix caller(function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t) /\
(forall z c,reached receipt_prefix caller receipt_rows z ->has_word z(strlit "nl")c ->8*w2n c<dimword 64).
Proof.
intros P Run Out Slot Nz High H Fit Sponge Data Front Above Room Cells.
destruct(credit_frames cut out logs P Run Cells)as(Logs & Field).
destruct Facts as(Bo & _ & _ & Id & (Cell & _) & _).
assert(Apart:forall a,log_packet_cells caller out logs a ->forall i,List.In i[0;8;16;48] ->a<>(bo+n2w i)%w).
{ intros a In i I Eq;subst a;destruct(Cells _ In)as[(_ & Off)|(Hi & _)].
- assert(W:before_writes bo rcs j(bo+n2w i)%w 8)by(split;[reflexivity|left;exists i;auto]).
specialize(Off _ _ W);lia.
- assert(i<=48)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite frame_slot_offset in Hi by(pose proof(w2n_lt hp);lia);lia. }
destruct(nonzero_scan_inputs caller bo rcs out logs hp j (path_mapped _ _ _ _ M0 Root)
Out Slot Nz High H Fit Sponge Data Bo Id Cell Front Above Room Apart Logs Field)as(Encoder & Count).
split;[|exact Count];intros en rv t At E;destruct(Encoder en rv t At E)as(K & Keep).
split;[exact K|intros a (Hi & _);exact(Keep a Hi)].
Qed.
End Before.

Definition credit_publication O bs log bo rcs j (caller:S) out (del:word 64):=del<>n2w 0 ->
exists logs hp,gas_cell caller out 16=panSem.Word logs /\
logs<>n2w 0 /\w2n heap_limit<=w2n(logs+n2w 8)%w /\
heap_ptr_at caller hp /\w2n out+96<=w2n hp<=w2n heap_limit /\
log_layout caller logs(receipt_source sponge_frontier hp) /\
w2n sponge_frontier<=w2n bo /\w2n bo+88<=w2n rcs /\w2n rcs+16*(j+1)+16<=w2n out /\
forall a,log_packet_cells caller out logs a ->credit_address O bs bo log caller rcs j a.
End Qaqo.

Module QbNf.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QwU QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QCB Qbm QbX QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ QaG.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QJJ QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.

Import QR3 QPD QJU Qpd QH6 Qfu QKq Qoq QOj.

Import QQ6 QL7 Qti.
Import QRG QRW QI2 QaD Qe6.
Import QSG QaB Qme QsB.
Import QaZ QbQ.
Import QJP QcR Qci Qay.

Import QU0 QTd Qag Qbq.
Import Qi3 QRm Qbew.
Local Opaque stable_push_rest.
 
Local Example tail_shape:raw_log_tail=stable_tail_shape.
Proof. reflexivity. Qed.
Local Example exclude_stable_push:
forallb(excluded_entry stable_push_mark outside_transaction)(functions guestAst)=true /\
excludes_site stable_push_mark outside_transaction stable_push_rest=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma inside_stable_site {F}(s t:state 64 F)q:code s=guest_table ->
reached stable_site s q t ->stable_push_mark q=true ->t=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site stable_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 exclude_stable_push) child v q t (child_code _ _ _ _ C E) Off Next);congruence. }
unfold stable_site in E;inversion E;subst;[eapply excluded_body;[exact(proj1 exclude_stable_push)|exact C|eassumption|reflexivity]|exact(proj2 exclude_stable_push)].
Qed.
Theorem factory_scratch {F}(s z len zero t:state 64 F)hp ls rv read n cap:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
ls=FEMPTY|+(strlit "esz",ValWord(n2w 8))|+(strlit "cap",ValWord cap) ->has_word s(strlit "nl")n ->
w2n n<=w2n cap ->8*w2n cap<dimword 64 ->
evaluate(function_body guestFn_lst_new,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
let writer:=set_var(strlit "stable_logs")rv(set_locals(locals s)z)in
evaluate(stable_length_write,writer)=(None,len) ->eval len stable_ptr_read=Some read ->
evaluate(zero_log_index,set_var(strlit "stable_lp")read len)=(None,zero) ->
evaluate(stable_copy_loop,zero)=(None,t) ->
forall a,scratch_word a ->memory t a=memory s a.
Proof.
intros M H Limit Els Nl Le Fit Run.
destruct(heap_list_vector_storage (set_locals ls(dec_clock s)) z hp rv (proj1 M) H Limit Run)
as(esz & c & Width & Count & Stop & Span & -> & Header & Base & Eight & Sixteen).
assert(esz=n2w 8 /\c=cap)as(-> & ->).
{ subst ls;unfold has_word in Width,Count;cbn[set_locals locals]in Width,Count;rewrite !FLOOKUP_UPDATE in Width,Count.
repeat match type of Width with context[decide ?P]=>destruct(decide P)as[E|E];[try discriminate E|try contradiction(E eq_refl)]end;
repeat match type of Count with context[decide ?P]=>destruct(decide P)as[E'|E'];[try discriminate E'|try contradiction(E' eq_refl)]end;
injection Width as <-;injection Count as <-;split;reflexivity. }
assert(Size:w2n(n2w 8*cap)%w=8*w2n cap)by(rewrite <-(n2w_w2n cap)at 1;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Fit;reflexivity).
rewrite Size in Span.
set(data:=heap_next hp(n2w 24))in *;intros writer Put Read Zero Loop a Hi.
assert(Mz:mapped z)by(exact(mapped_preserved _ _ _ _ Run M)).
assert(Ml:mapped len)by(exact(mapped_preserved _ _ _ _ Put Mz)).
pose proof(w2n_lt heap_limit)as Small.
assert(Addr:eval writer(increment(strlit "stable_logs")(n2w 8))=Some(ValWord(hp+n2w 8)%w))by(apply increment_eval;apply bind_same).
assert(Off:w2n(hp+n2w 8)%w=w2n hp+8)by(rewrite frame_slot_offset by lia;reflexivity).
assert(Nw:has_word writer(strlit "nl")n)by(apply bind_other;[discriminate|exact Nl]).
pose proof(stored_word writer len _ (Var Local(strlit "nl")) _ n Addr Nw Put)as(_ & _ & Away).
assert(L:has_word len(strlit "stable_logs")hp)by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));apply bind_same).
assert(B:gas_cell len hp 0=panSem.Word data).
{ unfold gas_cell in *;rewrite Away;[exact Base|intro E;pose proof(f_equal w2n E)as E1;rewrite Off,frame_slot_offset in E1 by lia;lia]. }
pose proof(list_field_value len _ hp 0 data read L B Read)as ->.
destruct(assignment_state _ _ _ _ Zero)as(v & [= <-] & ->).
set(en:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "stable_lp")(ValWord data)len))in *.
assert(Ne:has_word en(strlit "nl")n).
{ apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact Nw]]. }
assert(Pe:has_word en(strlit "stable_lp")data)by(apply bind_other;[discriminate|apply bind_same]).
assert(Ie:has_word en(strlit "i")(n2w 0))by apply bind_same.
rewrite(stable_copy_loop_scratch en t data n Ml Pe Ie Ne ltac:(lia)Loop a Hi).
change(memory len a=memory s a);rewrite Away.
- exact(list_keeps_scratch(set_locals ls(dec_clock s))z hp _ a(proj1 M)H Limit Run Hi).
- apply scratch_apart;[exact Hi|rewrite Off;lia].
Qed.
Local Ltac first_edge Path Edge Tail Mark :=
let Eq:=fresh "Eq" in let p:=fresh "child" in let v:=fresh "state" in
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(p & v & Edge & Tail)];[rewrite <-Eq in Mark;discriminate Mark|];inversion Edge;subst.
Local Ltac dead_stable Path C Mark :=
lazymatch type of Path with reached ?p ?s ?q ?t=>exfalso;
let Off:=fresh in assert(Off:excludes_site stable_push_mark outside_transaction p=true)by reflexivity;
pose proof(excluded_reach _ _ (proj1 exclude_stable_push) p s q t C Off Path);congruence end.
Lemma cap_guard {F}(x y:state 64 F)n:has_word x(strlit "stable_log_cap")n ->has_word x(strlit "nl")n ->8*w2n n<dimword 64 ->
evaluate(stable_cap_guard,x)=(None,y) ->exists cap,has_word y(strlit "stable_log_cap")cap /\has_word y(strlit "nl")n /\w2n n<=w2n cap /\8*w2n cap<dimword 64.
Proof.
intros Cap Nl Fit Run.
assert(G:eval x(Cmp asm.Equal(Var Local(strlit "stable_log_cap"))(Const(n2w 0)))=Some(ValWord(if decide(n=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Cap;change(Some(ValWord(if bool_decide(n=n2w 0)then n2w 1 else n2w 0:word 64))=Some(ValWord(if decide(n=n2w 0)then n2w 1 else n2w 0))).
unfold bool_decide;destruct(decide _);reflexivity. }
rewrite evaluate_eqn in Run;unfold stable_cap_guard in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord]in Run.
destruct(decide(n=n2w 0))as[Z|Z].
- subst n;rewrite ?fix_clock_evaluate in Run.
change(evaluate(Assign Local(strlit "stable_log_cap")(Const(n2w 1)),x)=(None,y))in Run.
destruct(assignment_state _ _ _ _ Run)as(v & [= <-] & ->).
exists(n2w 1);split;[apply bind_same|split;[apply bind_other;[discriminate|exact Nl]|split;vm_compute;[discriminate|reflexivity]]].
- change(evaluate(panLang.Skip,x)=(None,y))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-.
exists n;split;[exact Cap|split;[exact Nl|split;[lia|exact Fit]]].
Qed.
Lemma factory_entry {F}(y:state 64 F)body ls rt cap:code y=guest_table ->has_word y(strlit "stable_log_cap")cap ->
QJ.entry_call y(strlit "lst_new")stable_factory_args body ls rt ->
body=function_body guestFn_lst_new /\ls=FEMPTY|+(strlit "esz",ValWord(n2w 8))|+(strlit "cap",ValWord cap).
Proof.
intros C Cap (vs & Args & L & _).
assert(Two:extra.OPT_MMAP(eval y)stable_factory_args=Some[ValWord(n2w 8);ValWord cap]).
{ unfold stable_factory_args;cbn[extra.OPT_MMAP].
change(eval y(Var Local(strlit "stable_log_cap")))with(FLOOKUP(locals y)(strlit "stable_log_cap"));rewrite Cap;reflexivity. }
rewrite Two in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L.
destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- _;split;reflexivity.
Qed.
Theorem stable_push_after_copy_scratch {F}(s u:state 64 F)q hp n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "nl")n ->8*w2n n<dimword 64 ->
reached raw_log_tail s q u ->stable_push_mark q=true ->forall a,scratch_word a ->memory u a=memory s a.
Proof.
intros M H Limit Nl Fit At Mark a Hi;rewrite tail_shape in At;unfold stable_tail_shape in At.
first_edge At E1 P1 Mark.
first_edge P1 E2 P2 Mark;[dead_stable P2 (proj1 M) Mark|].
match goal with V:eval s(Var Local(strlit "nl"))=Some ?v |- _=>change(FLOOKUP(locals s)(strlit "nl")=Some v)in V;unfold has_word in Nl;rewrite Nl in V;injection V as <- end.
match goal with Run:evaluate(stable_cap_guard,?x)=(None,?y) |- _=>
assert(Cx:has_word x(strlit "stable_log_cap")n)by apply bind_same;
assert(Nx:has_word x(strlit "nl")n)by(apply bind_other;[discriminate|exact Nl]);
destruct(cap_guard x y n Cx Nx Fit Run)as(cap & Cy & Ny & Le & Fc);
pose proof(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) stable_cap_guard eq_refl x y None (proj1 M) Run)as Keep;
change((memory y,globals y)=(memory s,globals s))in Keep;injection Keep as Mem G;
assert(My:mapped y)by(exact(mapped_preserved _ _ _ _ Run M));
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite G;exact H)end.
unfold stable_factory in P2;first_edge P2 E3 P3 Mark.
- exfalso;lazymatch type of P3 with reached ?body ?x q u=>
assert(Off:excludes_site stable_push_mark outside_transaction body=true)by(eapply excluded_body;[exact(proj1 exclude_stable_push)|exact(proj1 My)|eassumption|reflexivity]);
pose proof(excluded_reach _ _ (proj1 exclude_stable_push) body x q u (child_code _ _ _ _ (proj1 My) E3) Off P3);congruence end.
- lazymatch goal with Ent:QJ.entry_call ?y (strlit "lst_new") _ ?body ?ls _ |- _=>
destruct(factory_entry y body ls _ cap(proj1 My)Cy Ent)as(-> & Els) end.
assert(C3:=child_code _ _ _ _ (proj1 My) E3).
unfold stable_factory_tail in P3;first_edge P3 E4 P4 Mark;[dead_stable P4 C3 Mark|].
assert(C4:=child_code _ _ _ _ C3 E4).
first_edge P4 E5 P5 Mark.
assert(C5:=child_code _ _ _ _ C4 E5).
first_edge P5 E6 P6 Mark;[dead_stable P6 C4 Mark|].
assert(C6:=child_code _ _ _ _ C5 E6).
first_edge P6 E7 P7 Mark;[dead_stable P7 C6 Mark|].
rewrite(inside_stable_site _ _ _ (child_code _ _ _ _ C6 E7) P7 Mark).
match goal with R:evaluate(function_body guestFn_lst_new,set_locals ?ls(dec_clock ?y))=(Some(panSem.Return ?rv),?z),
S:evaluate(stable_length_write,_)=(None,?st), V:eval ?st stable_ptr_read=Some ?read,
Z:evaluate(zero_log_index,_)=(None,?zero), Loop:evaluate(stable_copy_loop,?zero)=(None,?last) |- _=>
rewrite(factory_scratch y z st zero last hp ls rv read n cap My Hy Limit ltac:(first[exact Els|reflexivity]) Ny Le Fc R S V Z Loop a Hi),Mem;reflexivity end.
Qed.
End QbNf.

Module Q5f.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qan QnM QaG Qbc Qe6 Qme QaD Qgh QgV Qcx QbR.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6 Q8q.
Import QcK QaC Qac QaI Qay QwP QRo QIq QJP QKq QFl QazA QRN QQo QRm.
Import QdR QbU Qaj QTH QwE QaL QlU Qcl QTm QFO QJU Qoq Qfu QaB QaZ QbwI Qce QTZ QRD.
 
Definition deletion_scan:=vector_tail true.
Example rows_push:stable_push=push_unit true deletion_scan.
Proof. vm_compute;reflexivity. Qed.
Import Qbew QaoL QbNf.

 
Definition list_routine f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["alloc";"lst_new";"lst_push";"memcpy";"trap_with"]).
Example rows_scan:spine_target[strlit "out"]store_leaf stable_push_mark(fun f _=>list_routine f)receipt_rows=Some stable_push.
Proof. vm_compute;reflexivity. Qed.
Example list_pointer:forallb(Qah.entry_ok(strlit "scratch_ptr")list_routine)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma list_call_pointer {F}(u t:state 64 F) f args b ls rt v:code u=guest_table ->list_routine f=true ->QJ.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals u)(strlit "scratch_ptr").
Proof.
intros C L Enter Run.
exact(run_keeps_key(strlit "scratch_ptr")list_routine list_pointer(b,set_locals ls(dec_clock u))C
(allowed_callee(strlit "scratch_ptr")list_routine list_pointer u _ _ _ _ _ C Enter L)_ t Run).
Qed.
Example rows_count:Qcj.keeps_local(strlit "nl")raw_log_loop=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_sites:enclosing_on_spine stable_push_mark writer_site late receipt_rows=Some stable_push.
Proof. vm_compute;reflexivity. Qed.
Example rows_loop_marks:(check_marks [] raw_log_loop && writes_other_heap raw_log_loop && excludes_site mem_init_mark after_memory_init raw_log_loop)%bool=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_tail_marks:(check_marks [] after_receipt_rows && writes_other_heap after_receipt_rows && excludes_site mem_init_mark after_memory_init after_receipt_rows)%bool=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_push_marks:(check_marks [](function_body guestFn_lst_push) && writes_other_heap(function_body guestFn_lst_push) && excludes_site mem_init_mark after_memory_init(function_body guestFn_lst_push))%bool=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_observed:forallb(excluded_entry stable_push_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_mark:stable_push_mark stable_push=true.
Proof. vm_compute;reflexivity. Qed.
Lemma entry_same {F}(s:state 64 F) f args b ls rt b' ls' rt':QJ.entry_call s f args b ls rt ->QJ.entry_call s f args b' ls' rt' ->
b'=b /\ls'=ls /\rt'=rt.
Proof. intros(vs & A1 & L1 & _)(vs' & A2 & L2 & _);rewrite A1 in A2;injection A2 as <-;rewrite L1 in L2;injection L2 as <- <- <-;auto. Qed.
Lemma path_same {F} mark p p'(s u u':state 64 F) x:caller_path mark p u x s ->caller_path mark p' u' x s ->p=p' /\u=u'.
Proof.
intro A;revert p' u';induction A as[H|k sh e b s v Off E Sh _ IH|a b s mid Off E _ IH|k sh f args q s pc ls rt v mid Off Enter E S1 S2 _ IH];
intros p1 u1 B.
- inversion B;subst;try congruence;auto.
- inversion B;subst;[congruence|].
match goal with X:eval s e=Some ?w |- _=>assert(w=v)by congruence;subst w end;apply IH;assumption.
- inversion B;subst;[congruence|].
match goal with X:evaluate(a,s)=(None,?w) |- _=>assert(w=mid)by congruence;subst w end;apply IH;assumption.
- inversion B;subst;[congruence|].
match goal with X:QJ.entry_call _ _ _ _ _ _,Y:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct(entry_same _ _ _ _ _ _ _ _ _ X Y)as(? & ? & ?);subst end.
match goal with X:evaluate(?b,?e)=(Some(panSem.Return ?w),?z),Y:evaluate(?b,?e)=(Some(panSem.Return ?w'),?z') |- _=>
assert(w=w')by congruence;assert(z=z')by congruence;subst end.
apply IH;assumption.
Qed.

 
Lemma push_step (c x t:S)bo l P:mapped c ->reached receipt_prefix c stable_push x ->mapped x ->FLOOKUP(globals x)(strlit "bo")=Some(ValWord bo) ->
leaf_table_slot x bo 72 l ->vector_storage_frame x l P ->evaluate(stable_push,x)=(None,t) ->
exists w u,evaluate(deletion_scan,w)=(None,u) /\(forall k,k<>strlit "rl" ->FLOOKUP(locals w)k=FLOOKUP(locals x)k) /\
(forall a,P a ->memory w a=memory x a) /\mapped w /\memaddrs w=memaddrs x /\be w=be x /\
(forall lo,pointer_property(aligned_floor lo)x ->pointer_property(aligned_floor lo)w) /\
memory_globals t=memory_globals u /\memaddrs t=memaddrs u /\be t=be u /\
(FLOOKUP(globals w)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") /\forall a,scratch_word a ->memory w a=memory x a) /\
reached stable_push x deletion_scan w /\
forall q z,reached stable_push x q z ->writer_site q=true ->reached deletion_scan w q z.
Proof.
intros Mc From M Bo (Dom & Ptr) Live Run.
pose proof rows_push as Shape;rewrite Shape in Run;unfold push_unit in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
pose proof(ex_intro _ vs(conj Args(conj Look(normal_bind_clock _ _ _ _ _ _ _ Run))):QJ.entry_call x(strlit "lst_push")(receipt_list_args true)pc ls rt)as Enter.
assert(Types:shape_of rv=One /\shape_of rv=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock x=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_ && _)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1 & S2).
destruct(seq_done _ _ _ _ Tail)as(w & Store & Rest).
destruct(receipt_push_entry true x pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar x _ _ _ (gas_address_eval x _ _ _ Bo) Dom Ptr)as Read.
change(eval x(gas_load(strlit "bo")(list_slot_offset true))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
assert(Val:exists v,eval(set_var(list_slot_name true)rv(set_locals(locals x)z))(push_store_payload true)=Some(ValWord v)).
{ destruct(stored_value _ _ _ _ Store)as(v & Ev).
refine((fun H=>_)(remaining_receipt_store_shape c _(Var Local(strlit "rl"))(Var Local(strlit "stable_logs"))v(proj1 Mc)_ ltac:(cbn[remaining_receipt_stores List.In];auto)Ev));
[destruct H as(w0 & ->);exists w0;exact Ev|].
change(panLang.Store(Var Local(strlit "rl"))(Var Local(strlit "stable_logs")))with(pushed_store true).
refine(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ From _)(seq_left_run _ _ _));rewrite Shape;unfold push_unit.
exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2). }
destruct Val as(v & Val).
pose proof Call as Call0;rewrite Eq in Call.
destruct(pushed_vector_storage_frame x z w l P (list_slot_name true)(push_store_payload true) rv v M Live Call Val Store)as(_ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store)as(Loc & Glob).
destruct(evaluate_invariants _ _ _ _ Call0)as(D1 & _ & B1 & _);destruct(evaluate_invariants _ _ _ _ Store)as(D2 & _ & B2 & _).
exists w,u;split;[exact Rest|split;[|split;[exact Keep|split;[|split;[exact(eq_trans D2 D1)|split;[exact(eq_trans B2 B1)|split]]]]]].
- intros k Ne;rewrite Loc;exact(bind_other _ _ _ _ Ne)||(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]).
- exact(mapped_preserved _ _ _ _ Store(mapped_preserved _ _ _ _ Call0 M)).
- intros lo Top;unfold pointer_property;rewrite Glob.
pose proof rows_push_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1 & A2) & A3).
exact(returning_aligned_floor _ (set_locals ls(dec_clock x))z lo _(proj1 M)A1 A2 A3 Top Call0).
- split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]].
{ split;[rewrite Glob;exact(list_call_pointer x z(strlit "lst_push")_ _ _ _ _(proj1 M)eq_refl Enter Call0)|intros a Hi].
exact(push_keeps_scratch x z w l P(list_slot_name true)(push_store_payload true)rv v a M Live Call Val Store Hi). }
assert(Edge:reached stable_push x deletion_scan w).
{ rewrite Shape;unfold push_unit;eapply reached_child;[eapply reached_child;[apply reached_root|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call0 S1 S2)]|exact(seq_right_run _ _ _ _ Store)]. }
split;[exact Edge|intros q y At Mark].
pose proof(proj1 before_checks)as Closed;rewrite Shape in At;unfold push_unit in At.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(p & v0 & E1 & N1)];[discriminate Mark|].
inversion E1;subst.
+ match goal with E:QJ.entry_call x _ _ _ _ _,N:reached _ _ q y |- _=>
pose proof(excluded_body writer_site late Closed _ _ _ _ _ _(proj1 M)E eq_refl)as Quiet;
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M:code(set_locals _(dec_clock x))=guest_table)Quiet N);congruence end.
+ match goal with E:QJ.entry_call x _ _ ?b0 _ _ |- _=>destruct(entry_same _ _ _ _ _ _ _ _ _ Enter E)as(? & ? & ?);subst end.
match goal with X:evaluate(?b0,?e0)=(Some(panSem.Return ?w0),?z0) |- _=>rewrite Call0 in X;injection X as <- <- end.
destruct(reach_first _ _ _ _ N1)as[(<- & _)|(p1 & v1 & E2 & N2)];[discriminate Mark|].
inversion E2;subst.
* destruct(reach_first _ _ _ _ N2)as[(<- & _)|(p2 & v2 & E3 & _)];[discriminate Mark|inversion E3].
* match goal with X:evaluate(_,_)=(None,?v),N:reached _ ?v q y |- _=>pose proof(eq_trans(eq_sym Store)X)as Z;injection Z as Z;rewrite Z;exact N end.
Qed.
Import Qbg QUT.
Section Rows.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables (rcs:word 64)(j:N).
Variables (raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(before_writes bo rcs j).
Local Abbreviation Inv0:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Definition prefix_writes (b:word 64)(len:N):=Writes0 b len \/
((b=raw /\len=24) \/(b=rd /\len=8*rc)) \/(b=stb /\len=24) \/(b=sd /\len=8*sc).
Local Abbreviation Steady:=(steady O bs log prefix_writes).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first prefix_writes caller).
Hypothesis Free:free_regions O item bs arr tx msg prefix_writes.
 
Definition list_facts (off:N)(l d:word 64)(count cap:N):=
leaf_table_slot caller bo off l /\Steady(bo+n2w off)%w /\
vector_words caller l d count cap /\0<cap /\count<=cap /\w2n l+24<=w2n d /\
forall o,List.In o[0;8;16] ->Steady0(l+n2w o)%w.
Definition rows_facts:=list_facts 40 raw rd rn rc /\list_facts 72 stb sd sn sc /\
segment_apart raw 24 stb 24 /\segment_apart rd(8*rc)stb 24.
Hypothesis Facts:rows_facts.

Lemma steady_weaken a:Steady a ->Steady0 a.
Proof. intros(In0 & Out);split;[exact In0|intros b len W;exact(Out b len(or_introl W))]. Qed.
Lemma list_at z hp off l d count cap (P:footprint):Inv0 z ->heap_ptr_at z hp ->mapped z ->list_facts off l d count cap ->
prefix_writes d(8*cap) ->(forall a,P a ->w2n a+8<=w2n hp /\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\(w2n a+8<=w2n d \/w2n d+8*cap<=w2n a)) ->
leaf_table_slot z bo off l /\vector_storage_frame z l P.
Proof.
intros((Pz & _ & Sy) & _) H Mz((Dom & Cell) & Sc & (V1 & V2 & V3) & Pos & Size & Hd & Hw) Reg Apart.
unfold gas_cell in *.
split.
- split.
+ rewrite(proj2 Mz);rewrite <-(proj2 Mc);exact Dom.
+ unfold gas_cell;rewrite(Sy _(steady_weaken _ Sc));exact Cell.
- exists hp,d,count,cap;split;[exact H|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[|exact Apart]]]]]].
+ unfold vector_words,gas_cell;rewrite !Sy by(apply Hw;cbn;auto);auto.
+ pose proof Pz as(_ & (hq & _ & _ & _ & Hq & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit) & _).
pose proof(heap_fold z hp hq H Hq)as E;subst hq.
destruct(Free _ _ Reg)as((B & L & I & B1 & B2) & _);destruct(Fit B L I)as(_ & _ & End);lia.
Qed.

Theorem rows_exit z t:Inv0 z ->reached receipt_prefix caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) ->
exists w u,reached receipt_prefix caller deletion_scan w /\Carry w /\
FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\evaluate(deletion_scan,w)=(None,u) /\
memory_globals t=memory_globals u /\memaddrs t=memaddrs u /\be t=be u /\
(forall q y,reached receipt_rows z q y ->writer_site q=true ->reached deletion_scan w q y) /\
forall c,has_word z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Inv At Run;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz & Kz & Sz) & Lz);destruct Facts as(Raw & Stb & Hdr & Data).
destruct(carry_heap O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp & H & Al & Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached receipt_prefix caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(fixed_name receipt_prefix p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
 
destruct(spine_sound[strlit "out"]store_leaf stable_push_mark(fun f _=>list_routine f)receipt_rows z
(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))
ltac:(intros s0 t0 D _ _ L (E & G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])
ltac:(intros p s0 t0 Lf _ (E & G) Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(store_keeps_bindings _ _ _ _ Ev));exact E|rewrite(proj2(store_keeps_bindings _ _ _ _ Ev));exact G])
ltac:(intros p u0 f args b ls rt v t0 Lr _ Au (E & G) Enter Ev;split;[exact E|exact(eq_trans(list_call_pointer u0 t0 f args b ls rt v(path_code _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])
receipt_rows stable_push rows_scan z t(reached_root _ _)(conj eq_refl eq_refl)Run)as(x & t1 & Path & (Out & Ptr) & Push & D1 & D2 & D3).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(raw_log_loop,z)=(None,?m),B:caller_path _ _ _ after_receipt_rows ?m |- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(mapped_preserved _ _ _ _ Loop Mz)as M1.
 
set(P1:=fun a=>w2n a+8<=w2n hp /\(outside prefix_writes a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp /\outside prefix_writes a).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_ & _ & _ & _ & _ & Hd & _);rewrite frame_slot_offset;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,prefix_writes b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_ & (hq & _ & _ & _ & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit) & _).
pose proof(heap_fold z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B & L & Own & B1 & B2) & _);destruct(Fit B L Own)as(_ & _ & End);lia. }
assert(Rraw:prefix_writes raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:prefix_writes rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:prefix_writes stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:prefix_writes sd(8*sc))by(right;right;right;split;reflexivity).
destruct(list_at z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1 & Live1).
{ intros a(Hi & [Free1|(o & Io & ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold segment_apart in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_ & Sc & _);split;[|left;exact(proj2 Sc)].
exact(proj2(steady_span O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(steady_weaken _ Sc))). }
destruct(raw_log_loop_separated z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_ & Keep1).
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1 & A2) & A3).
pose proof(resuming_aligned_floor raw_log_loop z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1 & A2) & A3).
destruct stable_loop_routes as(_ & _ & _ & Replace & _).
destruct Top1 as(hp1 & H1 & (Grow1 & Lim1) & Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct(stable_push_after_copy u1 x stable_site hp1 M1 H1 Lim1
(cut_path_reaches _ _ _ _ _(replaced_caller_path stable_push_mark stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_ & Keep2).
assert(NoInit:forall p s args,reached after_receipt_rows u1 p s ->calls_here p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M1) A3 Visit)as Off.
destruct q;cbn[Qan.calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
pose proof(runtime_aligned_floor after_receipt_rows u1(w2n hp)(proj1 M1)NoInit stable_push_mark rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
 
pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi & _);lia);exact(Keep1 a I). }
pose proof Top2 as(hx & Hx & (Growx & Limx) & _).
destruct(list_at z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72 & Slot72) & (hz & dz & nz & cz & Hz & Vz & Pos & Size & Hd & (End & _) & Sep)).
{ intros a(Hi & Free1);split;[exact Hi|];pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia. }
pose proof(heap_fold z hp hz H Hz)as E;subst hz.
assert(Slot72x:leaf_table_slot x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite <-(proj2 Mz);exact Dom72|unfold gas_cell in *;rewrite Kept;[exact Slot72|]].
destruct Stb as(_ & Sc & _);split;[|left;exact(proj2 Sc)].
exact(proj2(steady_span O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(steady_weaken _ Sc))). }
assert(Live2:vector_storage_frame x stb P2).
{ exists hx,dz,nz,cz;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold vector_words,gas_cell in *;rewrite !Hw by(cbn;auto);exact Vz.
- intros a I;destruct(Sep a I);split;[lia|assumption]. }
destruct(push_step caller x t1 bo stb P2 Mc Atx Mx Bx Slot72x Live2 Push)as(w & u & Rest & Lw & Kw & Mw & Dw & Bw & Topw & E1 & E2 & E3 & (Pw & Sw) & Edge & Sites).
pose proof(reached_trans _ _ _ _ _ _ Atx Edge)as Atw.
exists w,u;split;[exact Atw|split;[|split;[|split;[exact Rest|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|split;[exact(eq_trans D3 E3)|split]]]]]]].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(steady_weaken a A))]]. }
refine(carry_region O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early prefix_writes Free caller z w hp Cz H(Topw _ Top2)_ _ _ _).
+ intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+ rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+ rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+ intros a _ Hi Free1;rewrite Kw by(exact(conj Hi Free1));apply Kept;exact(conj Hi(or_introl Free1)).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
- intros q y Aty Mark.
destruct(enclosing_on_spine_sound stable_push_mark writer_site late(proj1 before_checks)_ _ rows_sites z y q(proj1 Mz)Aty Mark)as(v & Pv & Inside).
destruct(path_same _ _ _ _ _ _ _ Path Pv)as(_ & <-).
exact(Sites q y Inside Mark).
-  
intros c Nl Fit;split;[exact(eq_trans Pw Ptr)|intros a (Hi & _)].
assert(Nu:has_word u1(strlit "nl")c)by(unfold has_word;rewrite(Qcj.keeps_local_sound(strlit "nl")(raw_log_loop,z)rows_count _ _ Loop(or_introl eq_refl));exact Nl).
rewrite(Sw a Hi).
rewrite(stable_push_after_copy_scratch u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit
(cut_path_reaches _ _ _ _ _(replaced_caller_path stable_push_mark stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(raw_log_loop_scratch z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
End Q5f.

Module QasM.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qao Qbo Qan QLX Qgh QgV Qcx QbR Qga Qbq Qbc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6.
Import QcK QaC Qac QaI Qay QwP QRo QIq QJP QKq QFl QazA QRN QQo QRm.
Import QdR QbU Qaj QTH QwE QUm QNW Qqq QaL QlU Qcl.
Import Q8q Q5f QaoL Qbew.
 
Definition encoder_keeps_scratch(caller:S)(del:word 64):=del<>n2w 0 ->forall en rv t,
reached receipt_prefix caller(function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t.
Definition log_count_small(caller:S)(del:word 64):=del<>n2w 0 ->forall z c,
reached receipt_prefix caller receipt_rows z ->has_word z(strlit "nl")c ->8*w2n c<dimword 64.
Example division_scratch:forallb(Qah.entry_ok(strlit "scratch_ptr")division_routines)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Before.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Variables (be0 rcs skey fee:word 64)(j:N).
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Hypothesis Free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Hypothesis Facts:before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j.
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->
has_word(set_locals ls(dec_clock u))(strlit "addr")key ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Hypothesis Encoder:forall en rv t,reached receipt_prefix caller(function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t.
Definition both(u:S):=Before u /\held caller u.
Lemma owned_below (u:S) b len:Pk u ->O b len ->w2n b+len<=w2n heap_limit.
Proof.
intros(_ & (hp & r1 & r2 & r3 & Ptr & Al & Lim & Rest) & _) I.
decompose[and]Rest;match goal with X:forall b0 len0,O b0 len0 ->_ |- _=>pose proof(X b len I) end;lia.
Qed.
Lemma both_leaves p s t:before_leaf p=true ->reached receipt_prefix caller p s ->both s ->evaluate(p,s)=(None,t) ->both t.
Proof.
intros Leaf At (Inv & Hk) Run;split.
- exact(before_leaves O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Root be0 rcs skey fee j Free Facts p s t Leaf At Inv Run).
- assert(Shape:exists a e,p=panLang.Store a e)by(destruct p;try discriminate Leaf;do 2 eexists;reflexivity);destruct Shape as(a & e & ->).
destruct(before_store O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts a e s t Leaf At Inv Run)as(dst & w & Ea & Ev & Reg).
destruct(Free dst 8 Reg)as((B & L & Ob & Lo & Hi) & _).
pose proof(owned_below s B L(proj1(proj1 Inv))Ob)as Cap.
refine(held_trans caller s t Hk(conj(f_equal(fun g=>FLOOKUP g(strlit "scratch_ptr"))(proj2(store_keeps_bindings _ _ _ _ Run)))_)).
intros x (High & _);refine(proj2(proj2(stored_word s t a e dst w Ea Ev Run))x _);intro E;subst x;lia.
Qed.
Lemma both_effects p u f args b ls rt v t:before_effect f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->both u ->QJ.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->both(set_locals(locals u)t).
Proof.
intros Good Here At (Inv & Hk) Enter Run;split.
{ exact(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scratch Query be0 rcs skey fee j Free Facts
p u f args b ls rt v t Good Here At Inv Enter Run). }
refine(held_data caller t(set_locals(locals u)t)eq_refl(held_trans caller u t Hk _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M;unfold before_effect in Good.
destruct(carry_heap O ws item bs pl rows n bo arr tx log buf msg fence first _ caller u(proj1 Inv))as(hp & H & Al & Lim).
destruct(bool_decide(f=strlit "create_ether"))eqn:Create.
- destruct(sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts p u f args b ls rt Create Good At Inv Enter)as(P & key & K & A).
assert(Writer:account_writer f args=true)by(unfold account_writer;rewrite Create;reflexivity).
exact(Writers p u f args b ls rt key v t Writer Here At Enter P K A Run).
- destruct(receipt_reader f)eqn:Reader.
{ destruct Enter as(vs & A & Look & Tick);rewrite(proj1 M)in Look.
exact(held_data u u t(receipt_read_env f Reader vs b ls rt Look(set_locals ls(dec_clock u))t _(proj1 M)Run)(held_refl u)). }
destruct(receipt_division f)eqn:Div.
{ unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ (proj1 M) Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock u))in *;split.
- exact(run_keeps_key(strlit "scratch_ptr")division_routines division_scratch(b,en)(proj1 M)(allowed_callee(strlit "scratch_ptr")division_routines division_scratch u _ _ _ _ _ (proj1 M) Enter eq_refl)_ t Run).
- intros a _;refine(run_memory_cell b en a (proj1 M) _ (b,en)(reached_root _ _)(checked_callee u _ _ _ _ _ (proj1 M) Enter) _ t Run).
split;intros;exfalso;match goal with R:reached b en ?q ?st |- _=>
pose proof(excluded_reach _ _ division_has_no_guest_stores b en q st (proj1 M) Ex R)as Bad;discriminate Bad end. }
change(is_allocator f=true)in Good;unfold is_allocator in Good;apply orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f.
+ split;[exact(list_call_pointer u t(strlit "lst_new")args b ls rt v(proj1 M)eq_refl Enter Run)|intros a (High & _)].
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);pose proof(mapped_body u _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(list_keeps_scratch(set_locals ls(dec_clock u))t hp v a(proj1 M)H Lim Run High).
+ assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
assert(Eb:b=function_body guestFn_encode_receipt)by(destruct Enter as(vs & _ & Look & _);exact(mapped_body u _ _ _ _ _ _ _ _(proj1 M)Fn Look));subst b.
refine(held_entry u ls t(Encoder _ v t _ Run)).
eapply reached_child;[exact At|];destruct p;cbn[Qan.calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter].
Qed.
Theorem before_exit_held cut:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
exists z t,caller_path raw_loop_parent receipt_rows z receipt_prefix caller /\both z /\evaluate(receipt_rows,z)=(None,t) /\
memory_globals cut=memory_globals t /\memaddrs cut=memaddrs t /\be cut=be t.
Proof.
intros P Run.
refine(spine_sound before_locals before_leaf raw_loop_parent before_effect receipt_prefix caller both
_ both_leaves both_effects receipt_prefix receipt_rows(proj1(proj2(proj2 before_checks)))caller cut(reached_root _ _)(conj _(held_refl caller))Run).
- intros s t D Dm B Lo (Inv & Hk);split;[|exact(held_data caller s t D Hk)].
exact(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t D Dm B Lo Inv).
- exact(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P).
Qed.
End Before.
End QasM.

Module Q2S.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qbc Qdt.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6 Q8q Q5f.
Import Qac QaI Qay Qan QavR Qba Qat Qaj QaD QaB QaZ QdR Qao Qa2 Qi4.
 
Definition deleted_read:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "out");panLang.Const(n2w 24)]).
Definition item_args:list(exp 64):=[Var Local(strlit "del");Var Local(strlit "i")].
Definition clear_args(args:list(exp 64)):=match args with [RField k(Var Local x)]=>bool_decide(k=1)&&bool_decide(x=strlit "s")|_=>false end.
Definition clear_effect(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "clear_account_preserving_balance")&&clear_args args.
Definition clear_cut(p:prog 64):=match p with panLang.Call(Some(None,None))f args=>clear_effect f args|_=>false end.
Definition scan_step(p:prog 64):=match p with
|DecCall s sh f [Var Local a;Var Local b] q=>
bool_decide(s=strlit "s")&&bool_decide(f=strlit "htab_item")&&bool_decide(a=strlit "del")&&bool_decide(b=strlit "i")&&
(keeps[strlit "del";strlit "s"]no_prog clear_effect q&&walk[strlit "del";strlit "s"]writer_site late no_prog clear_cut clear_effect(fun _ _=>false)q)
|_=>false end.
Definition no_effect(f:funname)(args:list(exp 64)):=false.
Definition scan_ok p:=match p with
|Dec k One e (Seq(If g a panLang.Skip)panLang.Skip)=>
bool_decide(k=strlit "del")&&(keeps[strlit "del"]scan_step no_effect a&&walk[strlit "del"]writer_site late scan_step scan_step no_effect no_effect a)
|_=>false end.
Definition scan_body:=match deletion_scan with Dec _ _ _ (Seq(If _ a _)_)=>a|_=>panLang.Skip end.
Definition scan_guard:exp 64:=Cmp asm.NotEqual(Var Local(strlit "del"))(panLang.Const(n2w 0)).
Example scan_shape:deletion_scan=Dec(strlit "del")One deleted_read(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip).
Proof. vm_compute;reflexivity. Qed.
Example scan_checked:scan_ok deletion_scan=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pair_field (u:S) x (a b c:panSem.v 64) v:FLOOKUP(locals u)x=Some(panSem.RStruct[a;b;c]) ->eval u(RField 1(Var Local x))=Some v ->v=b.
Proof. intros L E;cbn[eval lookup_kvar]in E;rewrite L in E;vm_compute in E;congruence. Qed.
Import QaoL.
Section Scan.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Variable W:word 64->N->Prop.
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first W caller).
Local Abbreviation Ok:=(writer_ok O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables (out del:word 64).
 
Definition scan_word (a:word 64):=steady O bs log W a \/held_word caller a.
Local Abbreviation Steady:=scan_word.
 
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->
has_word(set_locals ls(dec_clock u))(strlit "addr")key ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
 
Definition deletion_rows:=exists count stride keys ord,
(gas_cell caller del 24=Word count /\Steady(del+n2w 24)%w) /\(gas_cell caller del 8=Word stride /\Steady(del+n2w 8)%w) /\
(gas_cell caller del 32=Word keys /\Steady(del+n2w 32)%w) /\(gas_cell caller del 48=Word ord /\Steady(del+n2w 48)%w) /\
(forall off,List.In off[8;24;32;48] ->memaddrs caller(del+n2w off)%w) /\
forall index,w2n index<w2n count ->exists leaf,memory caller(order_slot ord index)=Word leaf /\Steady(order_slot ord index) /\
Key caller(keys+leaf*stride)%w.
Definition scan_facts:=has_word caller(strlit "out")out /\gas_cell caller out 24=Word del /\steady O bs log W(out+n2w 24)%w /\(del<>n2w 0 ->deletion_rows).
Hypothesis Facts:scan_facts.
Lemma scan_caller_mapped:mapped caller.
Proof. exact(path_mapped _ _ _ _ M0 Root). Qed.
Lemma scan_mapped p u:reached receipt_prefix caller p u ->mapped u.
Proof. exact(path_mapped _ _ _ _ scan_caller_mapped). Qed.
Lemma low_zero u:Pk u ->Key u(n2w 0).
Proof.
intro P;left;left;pose proof(packet_ws_span O ws item bs pl rows n bo arr tx log buf msg fence first u P).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
 
Definition scan_carry(u:S):=Carry u /\(del<>n2w 0 ->held caller u).
Lemma scan_carry_word u a:del<>n2w 0 ->scan_carry u ->scan_word a ->memory u a=memory caller a.
Proof. intros Nz(C & Hk) [A|A];[exact(proj2(proj2 C)a A)|exact(proj2(Hk Nz)a A)]. Qed.
Definition scan_inv(u:S):=scan_carry u /\has_word u(strlit "del")del.
Definition row_inv(u:S):=scan_inv u /\exists flag key v,FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[flag;ValWord key;v]) /\Key u key.
Lemma row_same K (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->List.In(strlit "del")K ->
(scan_inv s ->scan_inv t) /\(List.In(strlit "s")K ->row_inv s ->row_inv t).
Proof.
intros D Dm B L Id.
assert(A:scan_inv s ->scan_inv t).
{ intros((C & Hk) & X);split;[exact(conj(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first W caller s t D Dm B C)(fun Nz0=>held_data caller s t D(Hk Nz0)))|unfold has_word in *;now rewrite L]. }
split;[exact A|intros Is(X & flag & key & v & E & Kk);split;[exact(A X)|exists flag,key,v;split;[now rewrite L|]]].
exact(packet_key_keep bs tx log msg fence first s t key(keep_refl bs tx log msg fence first s t D Dm B)Kk).
Qed.
 
Lemma clear_operand p u f args b ls rt:clear_effect f args=true ->reached receipt_prefix caller p u ->row_inv u ->
QJ.entry_call u f args b ls rt ->Pk u /\exists key,Key u key /\has_word(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Good At(((C & _) & _) & flag & key & v & L & K) Enter;split;[exact(proj1 C)|exists key;split;[exact K|]].
unfold clear_effect in Good;apply andb_true_iff in Good as(Name & Good);apply bool_decide_spec in Name;subst f.
assert(Shape:exists k x,args=[RField k(Var Local x)] /\k=1 /\x=strlit "s").
{ unfold clear_args in Good;repeat match type of Good with context[match ?x with _=>_ end]=>destruct x;try discriminate Good end.
apply andb_true_iff in Good as(G1 & G2);apply bool_decide_spec in G1,G2;do 2 eexists;repeat split;assumption. }
destruct Shape as(k & x & -> & -> & ->).
destruct(one_param u _ _ b ls rt _ _ _(proj1(scan_mapped _ u At))(proj2(proj2 credit_decls))Enter)as(_ & w & E & ->).
pose proof(pair_field u _ _ _ _ _ L E)as X;injection X as ->.
unfold has_word;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma clear_keeps p u f args b ls rt v t:clear_effect f args=true ->calls_here p f args ->reached receipt_prefix caller p u ->row_inv u ->
QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->row_inv(set_locals(locals u)t).
Proof.
intros Good Here At Inv Enter Run.
destruct(clear_operand p u f args b ls rt Good At Inv Enter)as(P & key0 & K0 & A0).
assert(Writer:account_writer f args=true).
{ unfold clear_effect in Good;apply andb_true_iff in Good as(Name & _);unfold account_writer;rewrite Name;now rewrite orb_true_r. }
destruct(writer_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query p u f args b ls rt
Writer Here At Enter P key0 K0 A0 v t Run)as(_ & Pt & Kt).
pose proof(entry_keep bs tx log msg fence first u t ls Kt)as Ku.
pose proof(Writers p u f args b ls rt key0 v t Writer Here At Enter P K0 A0 Run)as Hw.
destruct Inv as(((C & Hk) & X) & flag & key & w & L & K).
split;[split;[|exact X]|exists flag,key,w;split;[exact L|]].
- split;[exact(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first W caller t(set_locals(locals u)t)eq_refl eq_refl eq_refl
(carry_writer O ws item bs pl rows n bo arr tx log buf msg fence first W caller u t C Pt Ku))|].
exact(fun Nz0=>held_data caller t(set_locals(locals u)t)eq_refl(held_trans caller u t(Hk Nz0)Hw)).
- exact(packet_key_keep bs tx log msg fence first u(set_locals(locals u)t)key(keep_locals bs tx log msg fence first u t(locals u)Ku)K).
Qed.
 
Lemma item_row p u i b ls rt v z:del<>n2w 0 ->reached receipt_prefix caller p u ->scan_inv u ->
QJ.entry_call u(strlit "htab_item")[Var Local(strlit "del");i]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->row_inv(set_var(strlit "s")v(set_locals(locals u)z)).
Proof.
intros Nz At (C & X) Enter Run;pose proof(scan_mapped p u At)as M.
assert(Fn:FLOOKUP guest_table(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(function_body guestFn_htab_item,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(@receipt_read_env HostMemory.HostMemory(strlit "htab_item")eq_refl)as Read.
assert(Data:memory_globals z=memory_globals u).
{ destruct Enter as(vs & A & Look & Tick);rewrite(proj1 M)in Look;exact(Read vs b ls rt Look(set_locals ls(dec_clock u))z _(proj1 M)Run). }
destruct(two_params u _ _ _ b ls rt _ _ _ _(proj1 M)Fn Enter)as(-> & w1 & index & E1 & _ & Ls).
unfold has_word in X;cbn[eval lookup_kvar]in E1;rewrite X in E1;injection E1 as <-.
set(en:=set_locals ls(dec_clock u))in *.
assert(T:has_word en(strlit "t")del /\has_word en(strlit "ordinal")index).
{ unfold has_word,en;rewrite Ls;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
destruct T as(T & Or).
destruct Facts as(_ & _ & _ & Rows);destruct(Rows Nz)as(count & stride & keys & ord & (C1 & S1) & (C2 & S2) & (C3 & S3) & (C4 & S4) & Dom & Row).
pose proof(proj1 C)as(P & Kc & _);pose proof(fun a=>scan_carry_word u a Nz C)as Sy.
assert(Slot:forall off w,List.In off[8;24;32;48] ->gas_cell caller del off=Word w ->Steady(del+n2w off)%w ->leaf_table_slot en del off w).
{ intros off w Io G Sc;split;[change(memaddrs u(del+n2w off)%w);rewrite(proj2 M),<-(proj2 scan_caller_mapped);exact(Dom off Io)|].
unfold gas_cell in *;change(memory u(del+n2w off)%w=Word w);rewrite(Sy _ Sc);exact G. }
assert(Same:scan_inv(set_var(strlit "s")v(set_locals(locals u)z))).
{ refine(proj1(row_same[strlit "del"]u(set_var(strlit "s")v(set_locals(locals u)z))Data(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))eq_refl)_ _(or_introl eq_refl))(conj C X)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- intros k [<-|[]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall k,Key u k ->Key(set_var(strlit "s")v(set_locals(locals u)z))k).
{ intros k;refine(packet_key_keep bs tx log msg fence first u(set_var(strlit "s")v(set_locals(locals u)z))k(keep_refl bs tx log msg fence first u(set_var(strlit "s")v(set_locals(locals u)z))Data _ _)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))). }
split;[exact Same|].
assert(Here:forall w,FLOOKUP(locals(set_var(strlit "s")w(set_locals(locals u)z)))(strlit "s")=Some w)
by(intro w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(item_return_cases en z del index count v T Or(Slot 24 count ltac:(cbn;auto)C1 S1)Run)as[E|(In0 & Tail)].
- rewrite Here,E;exists(ValWord(n2w 0)),(n2w 0),(ValWord(n2w 0));split;[reflexivity|rewrite <-E;exact(Keep _(low_zero u P))].
- destruct(Row index In0)as(leaf & Leaf & Sl & Kl).
destruct(item_tail_key en z del keys stride ord index leaf v T Or(Slot 32 keys ltac:(cbn;auto)C3 S3)(Slot 8 stride ltac:(cbn;auto)C2 S2)
(Slot 48 ord ltac:(cbn;auto)C4 S4)(eq_trans(Sy _ Sl)Leaf)Tail)as(w & E).
rewrite Here,E;exists(ValWord(n2w 1)),(keys+leaf*stride)%w,w;split;[reflexivity|rewrite <-E;exact(Keep _(Kc _ Kl))].
Qed.

Lemma step_shape p:scan_step p=true ->exists sh q,p=DecCall(strlit "s")sh(strlit "htab_item")item_args q /\
keeps[strlit "del";strlit "s"]no_prog clear_effect q=true /\
walk[strlit "del";strlit "s"]writer_site late no_prog clear_cut clear_effect(fun _ _=>false)q=true.
Proof.
unfold scan_step;intro H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
repeat rewrite andb_true_iff in H;destruct H as((((A & B) & C) & D) & K & L);apply bool_decide_spec in A,B,C,D;subst.
do 2 eexists;split;[reflexivity|split;assumption].
Qed.
Lemma row_invariant (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "del";strlit "s"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->row_inv s ->row_inv t.
Proof. intros D Dm B L;exact(proj2(row_same _ s t D Dm B L(or_introl eq_refl))(or_intror(or_introl eq_refl))). Qed.
Lemma scan_invariant (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "del"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->scan_inv s ->scan_inv t.
Proof. intros D Dm B L;exact(proj1(row_same _ s t D Dm B L(or_introl eq_refl))). Qed.
Lemma no_leaf p (s t:S):no_prog p=true ->reached receipt_prefix caller p s ->row_inv s ->evaluate(p,s)=(None,t) ->row_inv t.
Proof. intro Bad;discriminate Bad. Qed.
Lemma step_keeps p s t:del<>n2w 0 ->scan_step p=true ->reached receipt_prefix caller p s ->scan_inv s ->evaluate(p,s)=(None,t) ->scan_inv t.
Proof.
intros Nz Step At Inv Run;destruct(step_shape p Step)as(sh & q & -> & Keep & _).
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & Args & Look & Call & Tail & ->).
pose proof(ex_intro _ vs(conj Args(conj Look(Qme.normal_bind_clock _ _ _ _ _ _ _ Run))):QJ.entry_call s(strlit "htab_item")item_args b ls rt)as Enter.
assert(Types:shape_of v=sh /\shape_of v=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_ && _)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1 & S2).
pose proof(item_row _ s _ b ls rt v z Nz At Inv Enter Call)as Row.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2))as Next.
pose proof(keeps_sound[strlit "del";strlit "s"]no_prog clear_effect receipt_prefix caller row_inv row_invariant no_leaf
(fun p u f args b ls rt v t E H A I=>clear_keeps p u f args b ls rt v t E H A I)q Keep _ u Next Row Tail)as Final.
refine(scan_invariant u(leave_local s u(strlit "s"))eq_refl eq_refl eq_refl _(proj1 Final)).
intros k [<-|[]];unfold leave_local;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[E|_];[discriminate E|reflexivity].
Qed.
Lemma step_sites p s:del<>n2w 0 ->scan_step p=true ->reached receipt_prefix caller p s ->~stopped(fst(evaluate(p,s))) ->scan_inv s ->
forall q u,reached p s q u ->writer_site q=true ->Ok q u.
Proof.
intros Nz Step At Calm Inv q u In0 Mark;destruct(step_shape p Step)as(sh & r & -> & _ & Walk).
pose proof(scan_mapped _ s At)as M;pose proof(proj1 before_checks)as Closed.
destruct(reach_first _ _ _ _ In0)as[(<- & _)|(x & w & Edge & Next)];[discriminate Mark|].
pose proof(reached_child _ _ _ _ _ _ At Edge)as Atw.
assert(Calmw:~stopped(fst(evaluate(x,w))))by(intro B;exact(Calm(child_stopped(DecCall(strlit "s")sh(strlit "htab_item")item_args r)_ _ _ eq_refl Edge B))).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body writer_site late Closed _ _ _ _ _ _(proj1 M)E eq_refl)as Quiet end.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M:code(set_locals _(dec_clock s))=guest_table)Quiet Next);congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
pose proof(item_row _ s _ _ _ _ _ _ Nz At Inv E B)as Row end.
refine(walk_sound[strlit "del";strlit "s"]writer_site late no_prog clear_cut clear_effect(fun _ _=>false)receipt_prefix caller row_inv Ok(proj1 scan_caller_mapped)Closed
row_invariant no_leaf(fun p u f args b ls rt v t E H A I=>clear_keeps p u f args b ls rt v t E H A I)_ _ x Walk _ q u Atw Calmw Row Next Mark).
+ intros; discriminate.
+ intros p s0 Cut At0 _ Inv0 q0 t0 In1 Mark1.
assert(Shape:exists f args,p=panLang.Call(Some(None,None))f args /\clear_effect f args=true).
{ unfold clear_cut in Cut;destruct p;try discriminate Cut;destruct o as[[[?|][?|]]|];try discriminate Cut;do 2 eexists;split;[reflexivity|exact Cut]. }
destruct Shape as(f & args & -> & Eff).
pose proof(scan_mapped _ s0 At0)as M1.
assert(Here:q0=panLang.Call(Some(None,None))f args /\t0=s0).
{ destruct(reach_first _ _ _ _ In1)as[(E & F)|(y & w0 & Edge1 & Next1)];[auto|exfalso].
inversion Edge1;subst.
match goal with E:QJ.entry_call s0 _ _ _ _ _ |- _=>
pose proof(excluded_body writer_site late Closed _ _ _ _ _ _(proj1 M1)E ltac:(unfold clear_effect in Eff;apply andb_true_iff in Eff as(Name & _);apply bool_decide_spec in Name;subst f;vm_compute;reflexivity))as Quiet end.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M1:code(set_locals _(dec_clock s0))=guest_table)Quiet Next1);congruence. }
destruct Here as(-> & ->);split;[exact(proj1(proj1(proj1(proj1 Inv0))))|].
intros f0 args0 b0 ls1 rt1 _ [-> ->] Enter.
exact(proj2(clear_operand _ s0 f0 args0 b0 ls1 rt1 Eff At0 Inv0 Enter)).
Qed.

Theorem scan_exit w u:reached receipt_prefix caller deletion_scan w ->scan_carry w ->
FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") ->evaluate(deletion_scan,w)=(None,u) ->
(exists c,scan_inv c /\memory_globals u=memory_globals c /\memaddrs u=memaddrs c /\be u=be c) /\
forall q t,reached deletion_scan w q t ->writer_site q=true ->Ok q t.
Proof.
intros At C Out Run;pose proof(scan_mapped _ w At)as M.
pose proof scan_checked as Safe;rewrite scan_shape in *;cbn[scan_ok]in Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as(_ & Keep & Walk).
pose proof(proj2(proj2(proj1 C)))as Sy;destruct Facts as(Oc & Od & Sd & _).
pose proof(proj1 before_checks)as Closed.
pose proof Run as Run0;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval w deleted_read)as[val|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
assert(V:val=ValWord del).
{ refine(loaded_word w _ val(out+n2w 24)%w del Read _ _).
- unfold has_word in Oc;cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Out,Oc.
change(Some(ValWord(out+(n2w 24+n2w 0))%w)=Some(ValWord(out+n2w 24)%w));now rewrite(proj1 WORD_ADD_0).
- rewrite(Sy _ Sd);exact Od. }
subst val;change(set_locals _ w)with(set_var(strlit "del")(ValWord del)w)in Run;set(c:=set_var(strlit "del")(ValWord del)w)in *.
destruct(evaluate(_,c))as[res e]eqn:Body;injection Run as -> <-.
assert(Invc:scan_inv c).
{ split;[exact(conj(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first W caller w c eq_refl eq_refl eq_refl(proj1 C))(fun Nz0=>held_data caller w c eq_refl(proj2 C Nz0)))|].
unfold has_word,c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run(strlit "del")One deleted_read(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip)w(ValWord del)Read eq_refl))as Atc.
destruct(seq_done _ _ _ _ Body)as(mid & If0 & Skip0).
rewrite evaluate_eqn in Skip0;cbn[evaluate_body]in Skip0;injection Skip0 as <-.
pose proof(reached_child _ _ _ _ _ _ Atc(seq_left_run _ _ _))as Ati.
assert(G:exists g,eval c scan_guard=Some(ValWord g) /\(g=n2w 0 \/del<>n2w 0)).
{ pose proof If0 as I1;rewrite evaluate_eqn in I1;cbn[evaluate_body]in I1.
destruct(eval c scan_guard)as[[[g]| |]|]eqn:Eg;try discriminate I1;exists g;split;[reflexivity|].
destruct(decide(del=n2w 0))as[E|E];[left|right;exact E].
unfold scan_guard in Eg;cbn[eval lookup_kvar]in Eg;rewrite(proj2 Invc),E in Eg.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord g))in Eg;injection Eg as <-;reflexivity. }
destruct G as(g & Eg & Case).
pose proof(branch_run scan_guard scan_body panLang.Skip c g Eg)as Edge.
assert(Calmc:~stopped(fst(evaluate(If scan_guard scan_body panLang.Skip,c))))by exact(none_unstopped _ _ _ If0).
split.
- exists mid;split;[|split;[reflexivity|split;reflexivity]].
rewrite evaluate_eqn in If0;cbn[evaluate_body]in If0;rewrite Eg in If0;cbn[ValWord]in If0.
destruct(negb(bool_decide(g=n2w 0)))eqn:On.
+ assert(Nz:del<>n2w 0)by(destruct Case as[->|Nz];[discriminate On|exact Nz]).
refine(keeps_sound[strlit "del"]scan_step no_effect receipt_prefix caller scan_inv scan_invariant
(fun p s t L A I R=>step_keeps p s t Nz L A I R)_ scan_body Keep c mid(reached_child _ _ _ _ _ _ Ati Edge)Invc If0).
intros p u0 f args b ls rt v t Bad;discriminate Bad.
+ rewrite evaluate_eqn in If0;cbn[evaluate_body]in If0;injection If0 as <-;exact Invc.
- intros q t In0 Mark.
destruct(reach_first _ _ _ _ In0)as[(<- & _)|(x1 & w1 & E1 & N1)];[discriminate Mark|].
inversion E1;subst;match goal with R:eval w deleted_read=Some ?v0 |- _=>assert(v0=ValWord del)by congruence;subst v0 end.
change(set_var(strlit "del")(ValWord del)w)with c in N1.
destruct(reach_first _ _ _ _ N1)as[(<- & _)|(x2 & w2 & E2 & N2)];[discriminate Mark|].
inversion E2;subst.
2:{ destruct(reach_first _ _ _ _ N2)as[(<- & _)|(x3 & w3 & E3 & _)];[discriminate Mark|inversion E3]. }
destruct(reach_first _ _ _ _ N2)as[(<- & _)|(x3 & w3 & E3 & N3)];[discriminate Mark|].
pose proof(child_stopped(If scan_guard scan_body panLang.Skip)_ _ _ eq_refl E3)as Prop0.
inversion E3;subst.
match type of N3 with reached(if negb(bool_decide(?g0=_))then _ else _)_ _ _=>
match goal with R:eval _ _=Some(ValWord g0) |- _=>pose proof(eq_trans(eq_sym R)Eg)as Eqg;injection Eqg as Eqg;rewrite Eqg in N3,Prop0 end end.
destruct(negb(bool_decide(g=n2w 0)))eqn:On.
+ rewrite ?On in Prop0;assert(Nz:del<>n2w 0)by(destruct Case as[->|Nz];[discriminate On|exact Nz]).
refine(walk_sound[strlit "del"]writer_site late scan_step scan_step no_effect no_effect receipt_prefix caller scan_inv Ok(proj1 scan_caller_mapped)Closed
scan_invariant(fun p s t L A I R=>step_keeps p s t Nz L A I R)_ _ _ scan_body Walk _ q t(reached_child _ _ _ _ _ _ Ati Edge)_ Invc N3 Mark).
* intros; discriminate.
* intros; discriminate.
* intros p s Cut0 A0 Good0 I0 q0 t0 R0 Mk;exact(step_sites p s Nz Cut0 A0 Good0 I0 q0 t0 R0 Mk).
* intro B;exact(Calmc(Prop0 B)).
+ destruct(reach_first _ _ _ _ N3)as[(<- & _)|(x4 & w4 & E4 & _)];[discriminate Mark|inversion E4].
Qed.
End Scan.
End Q2S.

Module Qaek.
Import Qaqo.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qay Qbq Qbc QIq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6 Q8q Q5f QaoL QasM Q2S.
Import QaZ QJP.
Import QbU QaY QalL QaL QlU.

 
Lemma rows_count_word (z t:S):evaluate(receipt_rows,z)=(None,t) ->exists c,has_word z(strlit "nl")c.
Proof.
intro Run;destruct(seq_done _ _ _ _ Run)as(u & Loop & _);unfold raw_log_loop in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop.
destruct(eval z(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl"))))as[g|]eqn:G;[|discriminate Loop].
clear Loop;cbn[eval lookup_kvar]in G.
destruct(FLOOKUP(locals z)(strlit "i"))as[[[a]| |]|];try discriminate G;
destruct(FLOOKUP(locals z)(strlit "nl"))as[[[c]| |]|]eqn:N;try discriminate G.
exists c;exact N.
Qed.
Section Exit.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
 
Definition prefix_storage (caller:S):=
keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier /\
free_regions O item bs arr tx msg(prefix_writes bo rcs j raw rd stb sd rc sc) /\
before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j /\
rows_facts O bs bo log caller rcs j raw rd stb sd rn rc sn sc /\
scan_facts O bs tx log msg fence first caller(prefix_writes bo rcs j raw rd stb sd rc sc)out del /\
 
credit_publication O bs log bo rcs j caller out del.

Section Run.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variables start caller cut:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
 
Definition writers_hold:=forall p u f args b ls rt key v t,account_writer f args=true ->Qan.calls_here p f args ->
reached receipt_prefix caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->
has_word(set_locals ls(dec_clock u))(strlit "addr")key ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Hypothesis Writers:writers_hold.
Hypothesis Storage:prefix_storage caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Local Abbreviation W:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Local Abbreviation Ok:=(writer_ok O ws item bs pl rows n bo arr tx log buf msg fence first).
Lemma early_free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Proof. intros b len I;exact(proj1(proj2 Storage)b len(or_introl I)). Qed.
Lemma published_scan:encoder_keeps_scratch caller del /\log_count_small caller del.
Proof.
destruct Storage as(Scr & _ & Early0 & _ & (Out & _) & Pub).
assert(Both:del<>n2w 0 ->
(forall en rv t,reached receipt_prefix caller(function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t) /\
(forall z c,reached receipt_prefix caller receipt_rows z ->has_word z(strlit "nl")c ->8*w2n c<dimword 64)).
{ intro Nz;destruct(Pub Nz)as(logs & hp & Slot & Nonzero & High & H & Fit & Data & Front & Above & Room & Cells).
assert(LowOut:w2n sponge_frontier<=w2n out)by lia.
exact(credit_scan O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scr Query
be0 rcs skey fee j early_free Early0 Writers cut out logs hp P Run Out Slot Nonzero High H Fit (conj LowOut Scr) Data Front Above Room Cells). }
split;intro Nz;[exact(proj1(Both Nz))|exact(proj2(Both Nz))].
Qed.
Lemma early_exit:exists z t,caller_path raw_loop_parent receipt_rows z receipt_prefix caller /\
before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z /\(del<>n2w 0 ->held caller z) /\
evaluate(receipt_rows,z)=(None,t) /\memory_globals cut=memory_globals t /\memaddrs cut=memaddrs t /\be cut=be t.
Proof.
destruct(decide(del=n2w 0))as[Zero|Nz].
- destruct(before_exit O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j
early_free(proj1(proj2(proj2 Storage)))cut P Run)as(z & t & Path & Inv & Rest).
exists z,t;exact(conj Path(conj Inv(conj(fun Nz=>False_ind _(Nz Zero))Rest))).
- pose proof(proj1 published_scan)as Enc;destruct Storage as(Scr & _ & Early0 & _).
destruct(before_exit_held O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scr Query be0 rcs skey fee j
early_free Early0 Writers(Enc Nz)cut P Run)as(z & t & Path & (Inv & Hz) & Rest).
exists z,t;exact(conj Path(conj Inv(conj(fun _=>Hz)Rest))).
Qed.
Lemma rows_state z t:before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z ->(del<>n2w 0 ->held caller z) ->
reached receipt_prefix caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) ->
(exists c,scan_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del c /\
memory_globals t=memory_globals c /\memaddrs t=memaddrs c /\be t=be c) /\
forall q u,reached receipt_rows z q u ->writer_site q=true ->Ok q u.
Proof.
intros Inv Hz At Tail;pose proof(proj2 published_scan)as Small;destruct Storage as(_ & Free & Early0 & Rows & Scan & _).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(rows_exit O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Free Rows z t Inv At Tail)
as(w & u & Atw & C & Out & Last & D1 & D2 & D3 & Sites & Keep).
assert(Cw:scan_carry O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(held_trans caller z w(Hz Nz)_)].
destruct(rows_count_word z t Tail)as(cnt & Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
destruct(scan_exit O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Writers Scan w u Atw Cw Out Last)
as((c & Inv1 & E1 & E2 & E3) & Good).
split;[exists c;split;[exact Inv1|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|exact(eq_trans D3 E3)]]]|].
intros q y Aty Mark;exact(Good q y(Sites q y Aty Mark)Mark).
Qed.
 
Theorem prefix_exit:carry O ws item bs pl rows n bo arr tx log buf msg fence first W caller cut.
Proof.
destruct early_exit as(z & t & Path & Inv & Hz & Tail & D1 & D2 & D3).
destruct(rows_state z t Inv Hz(cut_path_reaches _ _ _ _ _ Path)Tail)as((c & ((C & _) & _) & E1 & E2 & E3) & _).
exact(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first W caller c cut(eq_trans D1 E1)(eq_trans D2 E2)(eq_trans D3 E3)C).
Qed.
Theorem prefix_writers:forall q u,reached receipt_prefix caller q u ->writer_site q=true ->Ok q u.
Proof.
refine(before_sites O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j
early_free(proj1(proj2(proj2 Storage)))cut P Run _).
intros z At Inv _.
destruct early_exit as(z1 & t & Path & Inv1 & Hz1 & Tail & _).
enough(Eq:z=z1)by(rewrite Eq;exact(proj2(rows_state z1 t Inv1 Hz1(cut_path_reaches _ _ _ _ _ Path)Tail))).
destruct before_checks as(_ & _ & _ & (Closed & Where & A & B) & _).
pose proof(proj1(path_mapped _ _ _ _ M0 Root))as Cc.
destruct(QQo.enclosing_on_spine_sound raw_loop_parent raw_loop_parent late Closed _ _ Where caller z receipt_rows Cc At eq_refl)as(v & Pv & Inside).
destruct(path_same _ _ _ _ _ _ _ Path Pv)as(_ & <-).
pose proof(path_code _ _ Cc _ _(cut_path_reaches _ _ _ _ _ Path))as Cv.
destruct(reach_first _ _ _ _ Inside)as[(_ & E)|(p & w & Edge & Next)];[exact(eq_sym E)||exact E|exfalso].
pose proof(child_code _ _ _ _ Cv Edge)as Cw;inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed _ _ _ _ Cw A Next)as X;discriminate X.
- pose proof(excluded_reach _ _ Closed _ _ _ _ Cw B Next)as X;discriminate X.
Qed.
Theorem prefix_entries:writer_entries O ws item bs pl rows n bo arr tx log buf msg fence first caller.
Proof.
intros p u f args b ls rt Name Here At Enter.
assert(Mark:writer_site p=true)by(destruct p;cbn[Qan.calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Name).
destruct(prefix_writers p u At Mark)as(Pu & Good);exact(conj Pu(Good f args b ls rt Name Here Enter)).
Qed.
End Run.

 
Section Closed.
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from QG.entry_call start lower.
Hypothesis Pairs:saved_pair_words QG.entry_call start lower.
Hypothesis World:witness_cache_after_workspaces start ws.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:prefix_storage caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Lemma prefix_query s key ret t:reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Proof.
intros At Ps A K Ev.
pose proof(reached_return_time _ _ _ _ At)as Le;rewrite Run,Ev in Le;cbn[snd]in Le.
exact(packet_query O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller s t key ret lower D Root At U Pairs Ev(N.le_trans _ _ _ Time Le)World Ps A K).
Qed.
Lemma prefix_held:writers_hold caller.
Proof.
intros p u f args b ls rt key v t Name Here At Enter Pu K A Ev.
set(en:=set_locals ls(dec_clock u))in *.
assert(In0:reached receipt_prefix caller b en).
{ eapply reached_child;[exact At|].
destruct p;cbn[Qan.calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Here0:at_prefix start caller b en)
by(split;[exact In0|exact(reached_trans _ _ _ _ _ _ Root(before_mark_call_origins _ _ _ _ _ _ _ _ _ _ At Here Enter))]).
pose proof(path_mapped _ _ _ _ M0(proj2 Here0))as Me.
pose proof(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)as Pe.
pose proof(entry_key bs tx log msg fence first u ls key K)as Ke.
pose proof(held_global_words input ctxt s0 k _ D(or_intror(or_introl eq_refl)))as Digest.
assert(Getter:forall s key0 ret w,at_prefix start caller(function_body guestFn_get_account)s ->Pk s ->has_word s(strlit "addr")key0 ->Key s key0 ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),w) ->held s w).
{ intros s key0 ret w Ats Ps As Ks Es.
pose proof(reached_return_time _ _ _ _(proj1 Ats))as Le;rewrite Run,Es in Le;cbn[snd]in Le.
exact(lookup_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k caller s w key0 ret lower D M0
(held_global_words input ctxt s0 k _ D(or_introl eq_refl))U Pairs Ats Ps As Ks Es(N.le_trans _ _ _ Time Le)). }
refine(held_entry u ls t _).
unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
- destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Me:code u=guest_table)Enter(proj1(proj2 credit_decls)))as(-> & _).
exact(create_held O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
- destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Me:code u=guest_table)Enter(proj2(proj2 credit_decls)))as(-> & _).
exact(clear_account_held O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
Qed.
Theorem receipt_prefix_exit:carry O ws item bs pl rows n bo arr tx log buf msg fence first(prefix_writes bo rcs j raw rd stb sd rc sc)caller cut.
Proof. exact(prefix_exit Layout(proj1 World)start caller cut M0 Base Root prefix_query prefix_held Storage P Run). Qed.




End Closed.
End Exit.
End Qaek.

Module QcEI.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import QkL.
Import QvU QbK QbW Qdh.
Import QcJ Qcb.
Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qbq Qf3 Qan.
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj.
Import Qg4 Qdb Qay Qbc Qbp Qmw Qn7 QUH QbbM Qbk Qae Qt5 QbCn QYl Qhv Qav QcZ Qi4 Qdq.
Import Q3C Qaej Qaek.

 
Local Abbreviation destroy_account:=(function_body guestFn_destroy_account).
Local Abbreviation set_account:=(function_body guestFn_set_account).
Local Abbreviation get_account:=(function_body guestFn_get_account).
Local Abbreviation create:=(function_body guestFn_create_ether).
Local Abbreviation clear_account:=(function_body guestFn_clear_account_preserving_balance).
Local Abbreviation copy_body:=(function_body guestFn_acct_copy).
Definition account_mark(p:prog 64):bool:=match p with
|DecCall x _ f _ _=>bool_decide(x=strlit "a")&&bool_decide(f=strlit "get_account_optional")
|Seq(panLang.Call(Some(None,None))f _)(DecCall _ _ g _ _)=>bool_decide(f=strlit "set_account")&&bool_decide(g=strlit "acct_is_empty")
|_=>false end.
Definition storage_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "outer")|_=>false end.
Definition account_names:=Eval vm_compute in quiet_names account_mark 200 tail_names.
Definition storage_names:=Eval vm_compute in quiet_names storage_mark 200 tail_names.
Definition account_quiet f:=existsb(fun k=>bool_decide(k=f))account_names.
Definition storage_quiet f:=existsb(fun k=>bool_decide(k=f))storage_names.
Definition below(p:prog 64):bool*bool:=match p with
|DecCall _ _ f _ b=>(account_quiet f&&excludes_site account_mark account_quiet b,false)
|Seq a b=>(excludes_site account_mark account_quiet a&&excludes_site account_mark account_quiet b,false)
|Dec _ _ _ b=>(false,excludes_site storage_mark storage_quiet b)|_=>(false,false) end.
Definition copied_to mark allow(p:prog 64):bool:=match p with Seq((panLang.Call(Some(Some(Local,dst),None))f [Var Local _])as c)q=>
bool_decide(f=strlit "acct_copy")&&bool_decide(dst=strlit "a")&&negb(mark p)&&excludes_site mark allow c&&
walk[strlit "addr";strlit "a"]mark allow account_store commits(calm_effect(fun _ _=>false)no_name)(fun _ _=>false)q|_=>false end.
Definition get_call(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "get_account")&&lookup_helper f args.
Definition clear_call(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_storage")&&addr_first args&&Nat.eqb(List.length args)1.
Definition destroy_only(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_account")&&addr_first args&&Nat.eqb(List.length args)1.
Definition storage_only(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_storage").
Example account_closed:forallb(excluded_entry account_mark account_quiet)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example storage_closed:forallb(excluded_entry storage_mark storage_quiet)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example mark_bodies:(account_mark get_account,account_mark commit,storage_mark clear_storage)=(true,true,true).
Proof. vm_compute;reflexivity. Qed.


Example account_entry_walks:forallb(walk[strlit "addr"]account_mark account_quiet no_prog(copied_to account_mark account_quiet)(calm_effect account_calls no_name)get_call)[create;clear_account]=true.
Proof. vm_compute;reflexivity. Qed.
Example storage_entry_walks:forallb(walk[strlit "addr"]storage_mark storage_quiet no_prog(copied_to storage_mark storage_quiet)(calm_effect account_calls no_name)storage_only)[create;clear_account]=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_walk:walk[strlit "addr"]storage_mark storage_quiet no_prog no_prog(calm_effect destroy_call no_name)clear_call destroy_account=true.
Proof. vm_compute;reflexivity. Qed.
Example commit_walk:walk[strlit "addr"]storage_mark storage_quiet no_prog no_prog(calm_effect commit_call no_name)destroy_only commit=true.
Proof. vm_compute;reflexivity. Qed.
Example prefix_entry_walks:walk[]account_mark account_quiet store_leaf no_prog(fun _ _=>true)account_writer receipt_prefix=true /\
walk[]storage_mark storage_quiet store_leaf no_prog(fun _ _=>true)account_writer receipt_prefix=true.
Proof. vm_compute;split;reflexivity. Qed.

Section Entries.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
 
Section Marked.
Variables (mark:prog 64->bool)(allow:funname->bool)(Site:prog 64->S->Prop).
Hypothesis Closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Definition marked (p:prog 64)(s:S):Prop:=~stopped(fst(evaluate(p,s))) ->forall q t,reached p s q t ->mark q=true ->Site q t.
Theorem marked_walk (en:S) key body cut calls nested:mapped en ->Pk en ->has_word en(strlit "addr")key ->
walk[strlit "addr"]mark allow no_prog cut(calm_effect calls no_name)nested body=true ->
(forall p u f args b ls rt,calls f args=true ->calls_here p f args ->reached body en p u ->Inv en key u ->
QJ.entry_call u f args b ls rt ->Rule b(set_locals ls(dec_clock u))) ->
(forall p u f args b ls rt,nested f args=true ->calls_here p f args ->reached body en p u ->Inv en key u ->
QJ.entry_call u f args b ls rt ->marked b(set_locals ls(dec_clock u))) ->
(forall p s,cut p=true ->reached body en p s ->Inv en key s ->marked p s) ->marked body en.
Proof.
intros M P A Walk Rules Nested CutSite Calm.
assert(Same:forall s t:S,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "addr"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->Inv en key s ->Inv en key t).
{ intros s t D Dm B Loc (Ps & Ks & As).
split;[exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first s t D Dm B Ps)|].
split;[exact(keep_trans bs tx log msg fence first en s t Ks(keep_refl bs tx log msg fence first s t D Dm B))|unfold has_word;rewrite Loc by(left;reflexivity);exact As]. }
assert(Init:Inv en key en)by exact(conj P(conj(keep_refl bs tx log msg fence first en en eq_refl eq_refl eq_refl)A)).
intros q0 t0;refine(walk_sound[strlit "addr"]mark allow no_prog cut(calm_effect calls no_name)nested body en(Inv en key)Site(proj1 M)Closed
Same ltac:(intros;discriminate)_ _ (fun p s C At Good I=>CutSite p s C At I Good)body Walk en q0 t0(reached_root _ _)Calm Init).
- intros p u f args b ls rt w t Eff Here At Iu Enter Ev.
unfold calm_effect in Eff;repeat rewrite orb_true_iff in Eff;destruct Eff as[[N0|R]|F0];[| |discriminate F0].
+ destruct(Rules p u f args b ls rt N0 Here At Iu Enter w t Ev)as(_ & Pt & Kt);destruct Iu as(Pu & Ku & Au).
pose proof(entry_keep bs tx log msg fence first u t ls Kt)as Kt0.
split;[exact(packet_locals O ws item bs pl rows n bo arr tx log buf msg fence first t _ Pt)|split;[|exact Au]].
exact(keep_trans bs tx log msg fence first en u _ Ku(keep_locals bs tx log msg fence first u t _ Kt0)).
+ pose proof Enter as(vs & _ & Look & _);pose proof(path_code _ _ (proj1 M) _ _ At)as Cu.
pose proof(arithmetic_reader_sound 10 f R vs b ls rt ltac:(rewrite <-Cu;exact Look) _ _ _ (Cu:code(set_locals ls(dec_clock u))=guest_table)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & B & _).
exact(Same u(set_locals(locals u)t)D Dm B(fun _ _=>eq_refl)Iu).
- intros p u f args b ls rt w y N0 Here At Iu Enter Ev.
exact(Nested p u f args b ls rt N0 Here At Iu Enter(return_unstopped _ _ _ _ Ev)).
Qed.
Hypothesis Commit:forall (en:S) key,mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->marked commit en.
Hypothesis Plain:forall p,commits p=true ->mark p=false.
Hypothesis PlainCall:forall o f args,mark(panLang.Call o f args)=false.
Hypothesis PlainReturn:forall e,mark(panLang.Return e)=false.
Lemma marked_commits (s:S) key p:mapped s ->Pk s ->Key s key ->has_word s(strlit "addr")key ->commits p=true ->marked p s.
Proof.
intros M P K A Shape;pose proof(Plain p Shape)as Un.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[dst|][h|]]|];try discriminate Shape;
destruct l as[|e1[|e2[|]]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape;
try(destruct e2;try discriminate Shape;destruct v;try discriminate Shape);destruct p2;try discriminate Shape;destruct e;try discriminate Shape.
rename w into ret0;cbn[commits]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as((F0 & X) & Y);apply bool_decide_spec in F0,X,Y;subst.
assert(Enters:forall b ls rt,QJ.entry_call s(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt ->
marked b(set_locals ls(dec_clock s))).
{ intros b ls rt Enter.
destruct(addr_entry s _ [Var Local(strlit "addr");Var Local(strlit "a")] b ls rt commit key _(proj1 M)(proj2(proj2(proj2(proj2 account_decls))))
ltac:(right;exists(strlit "a");split;[reflexivity|split;[intro E;discriminate E|reflexivity]])eq_refl A Enter)as(-> & Ae & _).
exact(Commit _ key(entry_mapped s ls M)(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first s ls P)(entry_key bs tx log msg fence first s ls key K)Ae). }
intros Calm q t At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(x & u & Edge & Tail)];[congruence|].
pose proof(child_stopped(Seq _ _)_ _ _ eq_refl Edge)as Prop1.
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(y & w & Inner & Rest)];[rewrite PlainCall in Mark;discriminate Mark|].
pose proof(child_stopped(panLang.Call(Some(None,None))_ _)_ _ _ eq_refl Inner)as Prop2.
inversion Inner;subst.
match goal with E:QJ.entry_call u _ _ y ?ls ?rt |- _=>exact(Enters y ls rt E(fun B=>Calm(Prop1(Prop2 B)))q t Rest Mark) end.
- destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(y & w & Inner & _)];[rewrite PlainReturn in Mark;discriminate Mark|inversion Inner].
Qed.

Lemma marked_tail (s u:S) hp top key q:mapped u ->Pk s ->Key s key ->Q3C.copied_account s hp top key u ->w2n hp+56<=w2n heap_limit ->
walk[strlit "addr";strlit "a"]mark allow account_store commits(calm_effect(fun _ _=>false)no_name)(fun _ _=>false)q=true ->
marked q u.
Proof.
intros M P K Init Room Walk Calm.
assert(Out:forall t,Q3C.copied_account s hp top key t ->Pk t /\keep s t).
{ intros t (H & Names & _);exact(packet_heap_keep O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top P H Names). }
assert(Same:forall x t:S,memory_globals t=memory_globals x ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "addr";strlit "a"] ->FLOOKUP(locals t)k=FLOOKUP(locals x)k) ->Q3C.copied_account s hp top key x ->Q3C.copied_account s hp top key t).
{ intros x t D Dm B Loc (H & Names & A1 & A2).
pose proof(f_equal fst D:memory t=memory x)as Mem;pose proof(f_equal snd D:globals t=globals x)as G.
split;[|split;[rewrite G;exact Names|split;unfold has_word;rewrite Loc by(cbn;auto);assumption]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold heap_ptr_at in *;rewrite ?G,?Mem,?Dm,?B;assumption. }
intros q0 t0;refine(walk_sound[strlit "addr";strlit "a"]mark allow account_store commits(calm_effect(fun _ _=>false)no_name)(fun _ _=>false)q u(Q3C.copied_account s hp top key)Site(proj1 M)Closed
Same _ _ ltac:(intros;discriminate)_ q Walk u q0 t0(reached_root _ _)Calm Init).
- intros p x t Leaf At (H & Names & A1 & A2) Run.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct p;try discriminate Leaf;destruct e;try discriminate Leaf;destruct b;try discriminate Leaf;
destruct l as[|e1[|e2[|]]];try discriminate Leaf;destruct e1;try discriminate Leaf;destruct v;try discriminate Leaf;destruct e2;try discriminate Leaf.
cbn[account_store]in Leaf;apply andb_true_iff in Leaf as(N0 & Off);apply bool_decide_spec in N0;apply N.leb_le in Off;subst.
destruct(store_above_frame x t _ _ Run(proj2 Mx))as(Lo & G & Dm & B & Mem).
split;[|split;[rewrite G;exact Names|unfold has_word;rewrite Lo;exact(conj A1 A2)]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold heap_ptr_at in *;rewrite ?G,?Dm,?B;try assumption.
intros y Low;rewrite <-(H9 y Low);apply Mem;intros dst Ev.
cbn[eval extra.OPT_MMAP]in Ev;unfold has_word in A2;rewrite A2 in Ev.
change(Some(ValWord(hp+(w+n2w 0))%w)=Some(ValWord dst))in Ev;rewrite(proj1 WORD_ADD_0)in Ev.
assert(E:dst=(hp+w)%w)by(injection Ev;intro E;exact(eq_sym E));clear Ev;subst dst.
pose proof(w2n_lt heap_limit)as Small;rewrite wadd by lia;lia.
- intros p x f args b ls rt v t Eff Here At Ix Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold calm_effect in Eff;cbn[no_name]in Eff;rewrite orb_false_r in Eff;cbn in Eff.
pose proof Enter as(vs & _ & Look & _).
pose proof(arithmetic_reader_sound 10 f Eff vs b ls rt ltac:(rewrite <-(proj1 Mx);exact Look) _ _ _ (proj1 Mx:code(set_locals ls(dec_clock x))=guest_table)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & B & _).
exact(Same x(set_locals(locals x)t)D Dm B(fun _ _=>eq_refl)Ix).
- intros p x C At Good Ix;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Out x Ix)as(Px & Kx).
refine(marked_commits x key p Mx Px(packet_key_keep bs tx log msg fence first s x key Kx K)(proj1(proj2(proj2 Ix)))C Good).
Qed.
Lemma marked_copy (s:S) key p:mapped s ->Pk s ->Key s key ->has_word s(strlit "addr")key ->copied_to mark allow p=true ->marked p s.
Proof.
intros M P K A Shape.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[[[] dst]|][h|]]|];try discriminate Shape;
destruct l as[|e1[|]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape.
cbn[copied_to]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as((((F0 & X) & Un) & Off) & Walk);
apply bool_decide_spec in F0,X;apply negb_true_iff in Un;subst.
intros Calm q0 t0 At0 Mark0.
destruct(reach_first _ _ _ _ At0)as[(<- & _)|(x & u0 & Edge & Tail)];[congruence|].
pose proof(child_stopped(Seq _ _)_ _ _ eq_refl Edge)as Prop1.
enough(Next:forall u,evaluate(panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local m0],s)=(None,u) ->marked p2 u).
{ inversion Edge;subst.
- pose proof(excluded_reach mark allow Closed _ _ _ _ (proj1 M)Off Tail);congruence.
- match goal with E:evaluate(_,s)=(None,u0) |- _=>exact(Next u0 E(fun B=>Calm(Prop1 B))q0 t0 Tail Mark0) end. }
- intros u Run;destruct(proj2(assigned_exit _ _ _ _ _ _ Run)eq_refl)as(b & ls & rt & v & w & Enter & Ev & Eu).
destruct(entry_shape s _ _ b ls rt _ _ _(proj1 M)Enter(proj1 credit_decls))as(-> & _).
pose proof P as((RM & _) & _);destruct RM as(hp & old & fresh & warm & Ptr & Al & Lim & _).
destruct(acct_copy_range(set_locals ls(dec_clock s))w hp v M Ptr Lim Ev)as(-> & Span & G & Mem).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & B & _).
refine(marked_tail s u hp(heap_next hp(n2w 56))key _ _ P K _ _ Walk);[subst u;exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Ev)(proj1 M))(eq_trans Dm(proj2 M)))| |lia].
assert(Gu:globals u=globals s|+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))))by(subst u;exact G).
assert(Other:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]. }
split;[|split;[|split]].
+ constructor.
* exact Ptr.
* unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
* exact(aligned_heap_next hp(n2w 56)).
* lia.
* apply Other;discriminate.
* apply Other;discriminate.
* subst u;exact Dm.
* subst u;exact B.
* intros y Low;subst u;exact(Mem y(or_introl Low)).
+ intros k I;apply Other;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I.
+ subst u;unfold has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A].
+ subst u;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
Qed.
End Marked.

 
Lemma self_marked mark allow Site p (en:S):forallb(excluded_entry mark allow)(functions guestAst)=true ->mapped en ->
(forall x u,child_run p en x u ->excludes_site mark allow x=true) ->(mark p=true ->Site p en) ->marked mark Site p en.
Proof.
intros Closed M Off Self _ q t At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(x & u & Edge & Tail)];[exact(Self Mark)|].
pose proof(excluded_reach mark allow Closed _ _ _ _ (child_code _ _ _ _ (proj1 M)Edge)(Off x u Edge)Tail);congruence.
Qed.
Definition account_site(q:prog 64)(t:S):Prop:=q=get_account \/q=commit ->Pk t /\exists key,has_word t(strlit "addr")key /\Key t key.
Definition storage_site(q:prog 64)(t:S):Prop:=q=clear_storage ->Pk t.
Lemma get_below (en:S) x u:mapped en ->child_run get_account en x u ->excludes_site account_mark account_quiet x=true.
Proof.
intros M Edge;inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>exact(excluded_body account_mark account_quiet account_closed _ _ _ _ _ _(proj1 M)E eq_refl) end.
- exact(eq_refl:excludes_site account_mark account_quiet(match get_account with DecCall _ _ _ _ b=>b|_=>panLang.Skip end)=true).
Qed.
Lemma commit_below (en:S) x u:child_run commit en x u ->excludes_site account_mark account_quiet x=true.
Proof. intro Edge;inversion Edge;subst;vm_compute;reflexivity. Qed.
Lemma clear_below (en:S) x u:child_run clear_storage en x u ->excludes_site storage_mark storage_quiet x=true.
Proof. intro Edge;inversion Edge;subst;vm_compute;reflexivity. Qed.


Lemma get_entry (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->marked account_mark account_site get_account en.
Proof.
intros M P K A;refine(self_marked account_mark account_quiet account_site get_account en account_closed M(fun x u E=>get_below en x u M E)_).
intros _ _;exact(conj P(ex_intro _ key(conj A K))).
Qed.
Lemma commit_entry (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->marked account_mark account_site commit en.
Proof.
intros M P K A;refine(self_marked account_mark account_quiet account_site commit en account_closed M(commit_below en)_).
intros _ _;exact(conj P(ex_intro _ key(conj A K))).
Qed.
Lemma storage_entry (en:S):mapped en ->Pk en ->marked storage_mark storage_site clear_storage en.
Proof. intros M P;exact(self_marked storage_mark storage_quiet storage_site clear_storage en storage_closed M(clear_below en)(fun _ _=>P)). Qed.
Lemma destroy_entry (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->marked storage_mark storage_site destroy_account en.
Proof.
intros M P K A;refine(marked_walk storage_mark storage_quiet storage_site storage_closed en key destroy_account no_prog destroy_call clear_call M P A destroy_walk _ _ ltac:(intros;discriminate)).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold destroy_call in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0 & First) & Len)|((F0 & First) & Len)];apply bool_decide_spec in F0;subst f.
+ destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt clear_storage 1 First Len(proj1(proj2(proj2 account_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & _).
exact(destroy_storage_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ Me Pe).
+ destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
exact(set_account_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold clear_call in Name;rewrite !andb_true_iff in Name;destruct Name as((F0 & First) & Len);apply bool_decide_spec in F0;subst f.
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt clear_storage 1 First Len(proj1(proj2(proj2 account_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & _).
exact(storage_entry _ Me Pe).
Qed.
Lemma commit_storage (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->marked storage_mark storage_site commit en.
Proof.
intros M P K A;refine(marked_walk storage_mark storage_quiet storage_site storage_closed en key commit no_prog commit_call destroy_only M P A commit_walk _ _ ltac:(intros;discriminate)).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold commit_call in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0 & First) & Len)|((F0 & First) & Len)];apply bool_decide_spec in F0;subst f.
+ destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt destroy_account 1 First Len(proj1(proj2(proj2(proj2 account_decls))))(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
exact(destroy_account_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
+ destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
exact(set_account_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold destroy_only in Name;rewrite !andb_true_iff in Name;destruct Name as((F0 & First) & Len);apply bool_decide_spec in F0;subst f.
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt destroy_account 1 First Len(proj1(proj2(proj2(proj2 account_decls))))(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
exact(destroy_entry _ key Me Pe Ke Ae).
Qed.
Lemma commits_plain p:commits p=true ->account_mark p=false /\storage_mark p=false.
Proof. intro H;destruct p;try discriminate H;destruct p1;try discriminate H;destruct o as[[[?|][?|]]|];try discriminate H;destruct p2;try(cbn in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end);split;reflexivity. Qed.

Section Writers.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\keep s t.
Section Body.
Variables (en:S)(key:word 64)(p:prog 64).
Hypothesis In0:List.In p[create;clear_account].
Hypothesis Here0:at_prefix start caller p en.
Hypothesis P:Pk en.
Hypothesis K:Key en key.
Hypothesis A:has_word en(strlit "addr")key.
Lemma body_mapped:mapped en.
Proof. exact(prefix_mapped start caller M0 _ _ Here0). Qed.
Lemma body_get q u f args b ls rt:get_call f args=true ->calls_here q f args ->reached p en q u ->Inv en key u ->QJ.entry_call u f args b ls rt ->
at_prefix start caller b(set_locals ls(dec_clock u)) /\b=get_account /\mapped(set_locals ls(dec_clock u)) /\Pk(set_locals ls(dec_clock u)) /\
Key(set_locals ls(dec_clock u))key /\has_word(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Name Here At Iu Enter;split.
- refine(prefix_inside start caller _ _ _ _ Here0 _);eapply reached_child;[exact At|].
destruct q;cbn[Qan.calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
- unfold get_call in Name;apply andb_true_iff in Name as(F0 & Name);apply bool_decide_spec in F0;subst f;apply andb_true_iff in Name as(First & Len).
exact(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt get_account 1 First Len
(proj2(proj2(proj2 lookup_decls)))(or_introl eq_refl)(path_mapped _ _ _ _ body_mapped At)K Iu Enter).
Qed.
Lemma body_storage q u f args b ls rt:storage_only f args=true ->reached p en q u ->Inv en key u ->QJ.entry_call u f args b ls rt ->
b=clear_storage /\mapped(set_locals ls(dec_clock u)) /\Pk(set_locals ls(dec_clock u)).
Proof.
intros Name At Iu Enter;pose proof(path_mapped _ _ _ _ body_mapped At)as Mu;apply bool_decide_spec in Name;subst f.
destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2(proj2 account_decls))))as(-> & _).
exact(conj eq_refl(conj(entry_mapped u ls Mu)(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first u ls(proj1 Iu)))).
Qed.
Lemma body_calls q u f args b ls rt:account_calls f args=true ->calls_here q f args ->reached p en q u ->Inv en key u ->
QJ.entry_call u f args b ls rt ->Rule b(set_locals ls(dec_clock u)).
Proof.
intros Name Here At Iu Enter;unfold account_calls in Name;destruct(bool_decide(f=strlit "get_account"))eqn:F0.
- assert(N1:get_call f args=true)by(unfold get_call;rewrite F0;exact Name).
destruct(body_get q u f args b ls rt N1 Here At Iu Enter)as(Edge & -> & Me & Pe & Ke & Ae).
exact(get_account_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key Edge Pe Ke Ae).
- destruct(body_storage q u f args b ls rt Name At Iu Enter)as(-> & Me & Pe);exact(destroy_storage_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ Me Pe).
Qed.
Theorem body_accounts:marked account_mark account_site p en.
Proof.
pose proof account_entry_walks as W;rewrite List.forallb_forall in W;specialize(W p In0).
refine(marked_walk account_mark account_quiet account_site account_closed en key p _ account_calls get_call body_mapped P A W body_calls _ _).
- intros q u f args b ls rt Name Here At Iu Enter.
destruct(body_get q u f args b ls rt Name Here At Iu Enter)as(_ & -> & Me & Pe & Ke & Ae);exact(get_entry _ key Me Pe Ke Ae).
- intros q s C At Is.
exact(marked_copy account_mark account_quiet account_site account_closed commit_entry(fun q H=>proj1(commits_plain q H))(fun _ _ _=>eq_refl)(fun _=>eq_refl)s key q
(path_mapped _ _ _ _ body_mapped At)(proj1 Is)(inv_key O ws item bs pl rows n bo arr tx log buf msg fence first en key s K Is)(proj2(proj2 Is))C).
Qed.
Theorem body_storages:marked storage_mark storage_site p en.
Proof.
pose proof storage_entry_walks as W;rewrite List.forallb_forall in W;specialize(W p In0).
refine(marked_walk storage_mark storage_quiet storage_site storage_closed en key p _ account_calls storage_only body_mapped P A W body_calls _ _).
- intros q u f args b ls rt Name Here At Iu Enter.
destruct(body_storage q u f args b ls rt Name At Iu Enter)as(-> & Me & Pe);exact(storage_entry _ Me Pe).
- intros q s C At Is.
exact(marked_copy storage_mark storage_quiet storage_site storage_closed commit_storage(fun q H=>proj2(commits_plain q H))(fun _ _ _=>eq_refl)(fun _=>eq_refl)s key q
(path_mapped _ _ _ _ body_mapped At)(proj1 Is)(inv_key O ws item bs pl rows n bo arr tx log buf msg fence first en key s K Is)(proj2(proj2 Is))C).
Qed.
End Body.

Variable cut:S.
Hypothesis Entries:writer_entries O ws item bs pl rows n bo arr tx log buf msg fence first caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Lemma writer_origin q u f args b ls rt:account_writer f args=true ->calls_here q f args ->reached receipt_prefix caller q u ->
QJ.entry_call u f args b ls rt ->exists key,List.In b[create;clear_account] /\at_prefix start caller b(set_locals ls(dec_clock u)) /\
Pk(set_locals ls(dec_clock u)) /\Key(set_locals ls(dec_clock u))key /\has_word(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Name Here At Enter;destruct(Entries q u f args b ls rt Name Here At Enter)as(Pu & key & Ku & Au);exists key.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M0 Root)At)as Mu.
split;[|split;[split|split;[exact(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)|split;[exact(entry_key bs tx log msg fence first u ls key Ku)|exact Au]]]].
- unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
+ destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2 credit_decls)))as(-> & _);left;reflexivity.
+ destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj2(proj2 credit_decls)))as(-> & _);right;left;reflexivity.
- eapply reached_child;[exact At|].
destruct q;cbn[Qan.calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
- exact(reached_trans _ _ _ _ _ _ Root(before_mark_call_origins _ _ _ _ _ _ _ _ _ _ At Here Enter)).
Qed.
Theorem prefix_accounts q t:reached receipt_prefix caller q t ->account_mark q=true ->account_site q t.
Proof.
refine(walk_sound[]account_mark account_quiet store_leaf no_prog(fun _ _=>true)account_writer receipt_prefix caller(fun _=>True)account_site(proj1(path_mapped _ _ _ _ M0 Root))account_closed
_ _ _ _ _ receipt_prefix(proj1 prefix_entry_walks)caller q t(reached_root _ _)(none_unstopped _ _ _ Run)Logic.I).
all:try(intros;exact Logic.I);try(intros;discriminate).
intros q0 u f args b ls rt v z Name Here At _ Enter Ev.
destruct(writer_origin q0 u f args b ls rt Name Here At Enter)as(key & I & Edge & Pe & Ke & Ae).
exact(body_accounts _ key b I Edge Pe Ke Ae(return_unstopped _ _ _ _ Ev)).
Qed.
Theorem prefix_storages q t:reached receipt_prefix caller q t ->storage_mark q=true ->storage_site q t.
Proof.
refine(walk_sound[]storage_mark storage_quiet store_leaf no_prog(fun _ _=>true)account_writer receipt_prefix caller(fun _=>True)storage_site(proj1(path_mapped _ _ _ _ M0 Root))storage_closed
_ _ _ _ _ receipt_prefix(proj2 prefix_entry_walks)caller q t(reached_root _ _)(none_unstopped _ _ _ Run)Logic.I).
all:try(intros;exact Logic.I);try(intros;discriminate).
intros q0 u f args b ls rt v z Name Here At _ Enter Ev.
destruct(writer_origin q0 u f args b ls rt Name Here At Enter)as(key & I & Edge & Pe & Ke & Ae).
exact(body_storages _ key b I Edge Pe Ke Ae(return_unstopped _ _ _ _ Ev)).
Qed.
 
Theorem helper_entries:
(forall x,reached receipt_prefix caller get_account x ->Pk x /\exists key,has_word x(strlit "addr")key /\Key x key) /\
(forall x,reached receipt_prefix caller commit x ->Pk x /\exists key,has_word x(strlit "addr")key /\Key x key) /\
(forall x,reached receipt_prefix caller clear_storage x ->Pk x).
Proof.
pose proof(f_equal(fun p=>fst(fst p))mark_bodies:account_mark get_account=true)as M1.
pose proof(f_equal(fun p=>snd(fst p))mark_bodies:account_mark commit=true)as M2.
pose proof(f_equal snd mark_bodies:storage_mark clear_storage=true)as M3.
split;[|split];intros x At.
- exact(prefix_accounts _ x At M1(or_introl eq_refl)).
- exact(prefix_accounts _ x At M2(or_intror eq_refl)).
- exact(prefix_storages _ x At M3 eq_refl).
Qed.
End Writers.


Section Closed.
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from QG.entry_call start lower.
Hypothesis Pairs:saved_pair_words QG.entry_call start lower.
Hypothesis World:witness_cache_after_workspaces start ws.
Hypothesis Storage:prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.

Definition helper_key (x:S):=exists key,has_word x(strlit "addr")key /\
(Qrf.separated_block_account_key bs key \/reserved_address_key x bs tx msg fence first key).
Theorem receipt_prefix_helpers:
(forall x,reached receipt_prefix caller get_account x ->Pk x /\helper_key x) /\
(forall x,reached receipt_prefix caller commit x ->Pk x /\helper_key x) /\
(forall x,reached receipt_prefix caller clear_storage x ->Pk x).
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
pose proof(prefix_entries O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)start caller cut M0 Base Root Query Held Storage P Run)as Entries.
destruct(helper_entries start caller M0 Base Root Query cut Entries Run)as(A & B & C).
assert(Form:forall x,(exists key,has_word x(strlit "addr")key /\Key x key) ->helper_key x).
{ intros x(key & E & [K|K]);exists key;split;[exact E|left;exact K|exact E|right;exact K]. }
split;[|split;[|exact C]];intros x At;[destruct(A x At)as(Px & Ex)|destruct(B x At)as(Px & Ex)];exact(conj Px(Form x Ex)).
Qed.
End Closed.
End Entries.
End QcEI.

Module QcEJ.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qbc Qay.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import QaNb Qbb Qcd Qbr Qdd Qaf Q6j QfL Qzt Qah Qiu QmK QG QcH Qap Qak Qie QbU Qjr QgV.
Import Qa5 Qi4.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Example tail_marks:forallb(excluded_entry tail_marker early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example continuation_after_start:
before_cut tail_marker ProofBatch0086.Qzt.journal_entry_mark ProofBatch0086.Qzt.before_journal_name message_continuation=false.
Proof. vm_compute;reflexivity. Qed.
Example scratch_names:forallb(fun k=>forallb(entry_ok k after_keccak_init)(functions guestAst)&&keeps_key k after_keccak_init initialized_attempt_tail)
[strlit "keccak_st";strlit "keccak_pad"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_tail {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site tail_marker early_calls a=true ->tail_marker(Seq a b)=false ->tail_marker p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Off Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ tail_marks _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem tail_scratch {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s initialized_attempt_tail u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;assert(Mark:tail_marker initialized_attempt_tail=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path) as [(E & _)|(q & t & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x initialized_attempt_tail u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_tail first_initializer _ entry u _ C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_tail sha_start _ a u _ Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_tail sponge_start _ b u _ Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
 
Theorem continuation_layout input ctxt s0 k (caller:S0) bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start message_continuation caller ->
FLOOKUP(globals caller)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->
keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier /\
FLOOKUP(globals caller)sk_key=Some(ValWord(block_key_address bs)) /\
exists log,FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals caller)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
w2n(block_key_address bs)+64<=w2n log /\w2n log+journal_bytes<=w2n tx.
Proof.
intros D start M Base Root Bs Ts Pos;pose proof(proj1 M)as C.
destruct ProofBatch0086.Qzt.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good continuation_after_start Root)as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In0;rewrite unique_initialized_tail in In0;destruct In0 as[<-|[]].
pose proof(tail_scratch start st M Base At)as Scr.
destruct(tail_transaction_floor input ctxt s0 k st _ caller bs tx D At Path Bs Ts Pos)as(j & Lo & Hi & J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
pose proof scratch_names as N0;cbn[forallb]in N0;rewrite !andb_true_iff in N0;destruct N0 as((N1 & N2) & (N3 & N4) & _).
split;[|split].
- unfold keccak_scratch_layout in *;rewrite(proj2(reached_keeps_key _ _ N1 _ _ _ _ Cs N2 Path)),(proj2(reached_keeps_key _ _ N3 _ _ _ _ Cs N4 Path));exact Scr.
- destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Path)),BG in Bs;injection Bs as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Path));exact Key.
- destruct journal_globals_fixed as((JStable & JK) & CStable & CK).
destruct(initialized_tail_journal start st M Base At)as(key & log & stop & (_ & _ & Cap & _) & _).
exists j;split;[rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ Cs JStable Path));exact J|split;[|exact(conj Lo Hi)]].
rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ Cs CStable Path));exact Cap.
Qed.
End QcEJ.

Module QdzF.
Import Qaqo.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qao.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q5Y Q3C Qaej Q9n Q3N QaaM Q8q Q5f Q2S Qaek QcEI QcEJ.
Import QeF Qoh QhZ QboA Qbb QfL Qah QmF Qb2 Qik QbU QalL QcA Qdn Qde Qhr QaQ.

Import QasM.
Section Caller.
Variables bs pl rows n bo arr:word 64.
 
Definition message_return (ws:word 64)(item:table_instance)(caller:S):=
exists O tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del,
indexed_transfer_tables caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
runtime_tables_owning caller bs tx msg fence first O /\
FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log) /\
(forall b len,cache_ownership ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->O b len) /\
free_regions O item bs arr tx msg(prefix_writes bo rcs j raw rd stb sd rc sc) /\
before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j /\
rows_facts O bs bo log caller rcs j raw rd stb sd rn rc sn sc /\
scan_facts O bs tx log msg fence first caller(prefix_writes bo rcs j raw rd stb sd rc sc)out del /\
credit_publication O bs log bo rcs j caller out del.

Variables (input:Basic.InputBlob)(ctxt:list(mlstring*struct_info))(s0:S)(k lower:N)(en caller cut b:S)(cells:word 64).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from QG.entry_call start lower.
Hypothesis Pairs:saved_pair_words QG.entry_call start lower.
Hypothesis Front:w2n sponge_frontier<=w2n bs.
Hypothesis En:reached QG.entry_call start tx_body en.
Hypothesis Guard:guarded_transaction_state b bo arr pl rows n bs cells en.
Hypothesis Path:reached tx_body en message_continuation caller.


 




Hypothesis Cache:entry_cache start caller bs arr.
Hypothesis Return:forall ws item,witness_cache_after_workspaces start ws ->
(exists hp,heap_ptr_at caller hp /\witness_storage_cache caller hp ws item) ->cache_placed caller ws bs ->message_return ws item caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.


 


 


End Caller.
End QdzF.

Module QaRa.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import QkL.
Import QvU QbK QbW Qdh.
Import QcJ Qcb.
Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.

Import Qoh Qao QbQ Qba Qci Qbn QbN Qa2 Qht Qaek Qck Qch Qalx QLX Qga Qbq Qan QnM QaG Qbc Qe6 Qme QaD QgV Qcx QbR.
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6 Q8q.
Import QcK QaC Qac QaI Qay QwP QRo QIq QJP QKq QazA QRN QQo QRm.
Import QdR QbU Qaj QTH QaL QlU Qcl QTm QFO QJU Qoq Qfu QaB QaZ QbwI Qce QTZ QRD.
Import Qbg QUT.
Import QcR Q5f Qgh QJJ QLf QOj QwE QFl QaBD Qa4b QeY QbX QTd QTc QbG QqW Quk QVK.
Import alist.
 
Definition directory_word (tx:word 64) outer (a:word 64):=
a=(tx+n2w 32)%w \/exists b len,instance_segments outer b len /\contained_word b len a.

Definition directory_store_clear (caller:S) tx outer:=
forall a e s,List.In (panLang.Store a e)(invariant_sites receipt_leaf receipt_prefix) ->
reached receipt_prefix caller (panLang.Store a e)s ->
forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->
forall c,directory_word tx outer c ->misses_words c dst(flatten v).

Definition directory_push_header (caller:S)(tx:word 64):=
forall s,reached receipt_prefix caller (function_body guestFn_lst_push)s ->
exists l data n cap,
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) /\
FLOOKUP(locals s)(strlit "esz")=Some(ValWord(n2w 8)) /\
gas_cell s l 0=panSem.Word data /\gas_cell s l 8=panSem.Word n /\gas_cell s l 16=panSem.Word cap /\
w2n l+24<=w2n tx /\w2n n<=w2n cap /\w2n cap<=w2n heap_limit.

Section Vectors.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables (rcs:word 64)(j:N).
Variables (raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(before_writes bo rcs j).
Local Abbreviation Inv0:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation prefix_writes:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Hypothesis Free:free_regions O item bs arr tx msg prefix_writes.
Hypothesis Facts:rows_facts O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words (hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp /\(outside prefix_writes a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words (hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp /\outside prefix_writes a.
Lemma raw_push_vector (s u:S) q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->reached raw_log_loop s q u ->raw_push_mark q=true ->
FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot u bo 40 l /\vector_storage_frame u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold raw_log_loop in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(reach_first _ _ _ _ Next)as[(_ & <-)|(q1 & v1 & E1 & N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site raw_push_mark outside_transaction q1=true).
{ unfold raw_log_row in E1;inversion E1;subst;[eapply excluded_body;[exact Closed|exact(proj1 M:code(dec_clock s)=guest_table)|eassumption|reflexivity]|reflexivity]. }
pose proof(excluded_reach _ _ Closed _ _ _ _(child_code _ _ _ _(proj1 M:code(dec_clock s)=guest_table)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ lazymatch goal with Run:evaluate(raw_log_row,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
destruct(raw_log_row_separated(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New & Kept);
refine(IH(clock z) ltac:(lia) z (mapped_preserved _ _ _ _ Run M)_ _ New Next eq_refl);
[rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")outside_block_callers raw_log_row=true) _ _ Run);exact Bo0
|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold gas_cell in *;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+ exfalso;lazymatch goal with H:evaluate(raw_log_row,_)=(Some panSem.Continue,_) |- _=>exact(byte_flow_sound raw_log_row eq_refl _ _ _ H)end.
Qed.
Lemma rows_vectors z hp:Inv0 z ->reached receipt_prefix caller receipt_rows z ->heap_ptr_at z hp ->
(forall q u,reached raw_log_loop z q u ->raw_push_mark q=true ->
FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot u bo 40 raw /\vector_storage_frame u raw(loop_words hp)) /\
forall u1 x,evaluate(raw_log_loop,z)=(None,u1) ->caller_path stable_push_mark stable_push x after_receipt_rows u1 ->
FLOOKUP(globals x)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot x bo 72 stb /\vector_storage_frame x stb(push_words hp).
Proof.
intros Inv At H;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz & Kz & Sz) & Lz);destruct Facts as(Raw & Stb & Hdr & Data).
pose proof Pz as((RM & _) & _);destruct RM as(hq & old & fresh & warm & Hq & Al & Lim & _).
pose proof(heap_fold z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached receipt_prefix caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(fixed_name receipt_prefix p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
 
pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_ & _ & _ & _ & _ & Hd & _);rewrite frame_slot_offset;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,prefix_writes b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_ & (hq & _ & _ & _ & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit) & _).
pose proof(heap_fold z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B & L & Own & B1 & B2) & _);destruct(Fit B L Own)as(_ & _ & End);lia. }
assert(Rraw:prefix_writes raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:prefix_writes rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:prefix_writes stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:prefix_writes sd(8*sc))by(right;right;right;split;reflexivity).
destruct(list_at O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1 & Live1).
{ intros a(Hi & [Free1|(o & Io & ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold segment_apart in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_ & Sc & _);split;[|left;exact(proj2 Sc)].
exact(proj2(steady_span O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(steady_weaken O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
split.
{ intros q u Vis Mark;exact(raw_push_vector z u q raw(loop_words hp)Mz Bz Slot40 Slot1 Live1 Vis Mark). }
intros u1 x Loop Path1.
pose proof(mapped_preserved _ _ _ _ Loop Mz)as M1.
assert(Atx:reached receipt_prefix caller stable_push x).
{ refine(reached_trans _ _ _ _ _ _ At _);refine(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Loop))_).
exact(cut_path_reaches _ _ _ _ _ Path1). }
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
destruct(raw_log_loop_separated z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_ & Keep1).
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1 & A2) & A3).
pose proof(resuming_aligned_floor raw_log_loop z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1 & A2) & A3).
destruct stable_loop_routes as(_ & _ & _ & Replace & _).
destruct Top1 as(hp1 & H1 & (Grow1 & Lim1) & Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct(stable_push_after_copy u1 x stable_site hp1 M1 H1 Lim1
(cut_path_reaches _ _ _ _ _(replaced_caller_path stable_push_mark stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_ & Keep2).
assert(NoInit:forall p s args,reached after_receipt_rows u1 p s ->calls_here p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M1) A3 Visit)as Off.
destruct q;cbn[Qan.calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
pose proof(runtime_aligned_floor after_receipt_rows u1(w2n hp)(proj1 M1)NoInit stable_push_mark rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
 
pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi & _);lia);exact(Keep1 a I). }
pose proof Top2 as(hx & Hx & (Growx & Limx) & _).
destruct(list_at O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72 & Slot72) & (hz & dz & nz & cz & Hz & Vz & Pos & Size & Hd & (End & _) & Sep)).
{ intros a(Hi & Free1);split;[exact Hi|];pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia. }
pose proof(heap_fold z hp hz H Hz)as E;subst hz.
assert(Slot72x:leaf_table_slot x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite <-(proj2 Mz);exact Dom72|unfold gas_cell in *;rewrite Kept;[exact Slot72|]].
destruct Stb as(_ & Sc & _);split;[|left;exact(proj2 Sc)].
exact(proj2(steady_span O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(steady_weaken O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
assert(Live2:vector_storage_frame x stb P2).
{ exists hx,dz,nz,cz;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold vector_words,gas_cell in *;rewrite !Hw by(cbn;auto);exact Vz.
- intros a I;destruct(Sep a I);split;[lia|assumption]. }
exact(conj Bx(conj Slot72x Live2)).
Qed.
End Vectors.

Definition store_node (p:prog 64):=match p with panLang.Store _ _=>true|_=>false end.
Definition early_stop p:=raw_loop_parent p || before_leaf p.
Definition one_word s:=match s with One=>true|_=>false end.
Definition push_entry_mark(p:prog 64):=match p with
|Dec k One (panLang.Load One(Op asm.Add[Var Local l;panLang.Const w]))(Dec c One _ _)=>
bool_decide(k=strlit "n") && bool_decide(c=strlit "cap") && bool_decide(l=strlit "l") && bool_decide(w=n2w 8)
|_=>false end.
Definition push_node b:=if b:bool then stable_push_mark else raw_push_mark.
Definition other_push p:=push_command p && negb(raw_push_mark p || stable_push_mark p).
Definition is_push_call f:=bool_decide(f=strlit "lst_push").
Example early_store_checks:
forallb(excluded_entry before_leaf late)(functions guestAst)=true /\
walk before_locals before_leaf late before_leaf early_stop before_effect(fun _ _=>false)receipt_prefix=true /\
excludes_site before_leaf late receipt_rows=true /\
forallb(excluded_entry raw_loop_parent Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Example direct_store_sites:
filter(fun p=>store_node p && negb(before_leaf p))(invariant_sites receipt_leaf receipt_prefix)=
[pushed_store false;stable_length_write;stable_element_store;pushed_store true].
Proof. vm_compute;reflexivity. Qed.
Example copied_length_checks:
forallb(excluded_entry stable_write_seq outside_transaction_entry)(functions guestAst)=true /\
checked_spine stable_write_seq outside_transaction_entry receipt_prefix=true /\
shape_spine stable_write_seq(strlit "nl")one_word false receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Example push_entry_checks:
(forallb(declaration_origin push_entry_mark is_push_call)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent push_entry_mark no_origin)(fun _=>true))(functions guestAst)=true) /\
excludes_site(disallowed_parent push_entry_mark no_origin)(fun _=>true)receipt_prefix=true /\
push_entry_mark receipt_prefix=false /\push_entry_mark(function_body guestFn_lst_push)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Definition prefix_callees:=Eval vm_compute in QcM.call_closure 5000 [](QcM.callees receipt_prefix).
Definition below_prefix f:=existsb(fun g=>bool_decide(g=f))prefix_callees.
Example push_call_checks:
forallb(excluded_entry other_push below_prefix)(functions guestAst)=true /\excludes_site other_push below_prefix receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example push_call_sites:forall b,
forallb(fun p=>match bound_call_signature p with Some _=>true|_=>false end)(guest_sites(push_node b)receipt_prefix)=true /\
List.Forall(fun p=>bound_call_signature p=receipt_push_signature b)(guest_sites(push_node b)receipt_prefix).
Proof. destruct b;vm_compute;repeat constructor. Qed.
Lemma one_word_shape sh:one_word sh=true ->sh=One.
Proof. destruct sh;try discriminate;reflexivity. Qed.
Lemma vector_weaken (s:S) l (P Q:footprint):(forall a,Q a ->P a) ->vector_storage_frame s l P ->vector_storage_frame s l Q.
Proof. intros Sub(hp & d & c & k & H & V & A & B & C & E & Sep);exists hp,d,c,k;repeat(split;[assumption|]);intros a I;exact(Sep a(Sub a I)). Qed.
Lemma misses_one c dst w:c<>dst ->misses_words c dst(flatten(ValWord w:panSem.v 64)).
Proof. intro N;split;[exact N|exact I]. Qed.

Section Directory.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variables start caller cut:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Hypothesis Storage:prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Local Abbreviation W:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Local Abbreviation Inv0:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Words:=(push_words bo rcs j raw rd stb sd rc sc).
Lemma dir_mapped:mapped caller.
Proof. exact(path_mapped _ _ _ _ M0 Root). Qed.
Lemma dir_free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Proof. intros b len I;exact(proj1(proj2 Storage)b len(or_introl I)). Qed.
Lemma dir_rows:exists z,caller_path raw_loop_parent receipt_rows z receipt_prefix caller /\Inv0 z.
Proof.
destruct(before_exit O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j
dir_free(proj1(proj2(proj2 Storage)))cut P Run)as(z & t & Path & Inv & _);exists z;exact(conj Path Inv).
Qed.
Lemma dir_heap hp:heap_ptr_at caller hp ->w2n hp<=w2n heap_limit /\w2n first+88<=w2n hp /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first.
Proof.
intro H;destruct P as(_ & (hq & old & fresh & warm & Hq & _ & Lim & _ & A & B & C & D & _) & _).
pose proof(heap_fold caller hp hq H Hq)as E;subst hq;auto.
Qed.
 
Lemma directory_outside hp outer src:heap_ptr_at caller hp ->storage_iterator_directory caller tx hp outer src ->
forall c,directory_word tx outer c ->Words hp c.
Proof.
intros H (_ & (_ & Slot) & Row & _) c I;destruct(dir_heap hp H)as(Lim & Hi & A & B & C).
destruct Storage as(_ & Free & _).
destruct I as[->|(b & len & Seg & Con)].
- assert(E:w2n(tx+n2w 32)%w=w2n tx+32)by(apply frame_slot_offset;pose proof(w2n_lt fence);lia).
split;[lia|intros b len I;destruct(Free b len I)as(_ & _ & Off & _);lia].
- pose proof(row_segments_below caller hp outer b len Row Seg)as Below;destruct Con as(C1 & C2);split;[lia|].
intros b0 len0 I;destruct(Free b0 len0 I)as((B0 & L0 & Own & D1 & D2) & _).
destruct P as(_ & (hq & old & fresh & warm & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fresh & _ & (Group & _) & _) & _).
pose proof(heap_fold caller hp hq H Hq)as E;subst hq.
assert(Fourth:exists f,List.In f fresh /\represents_block_row caller tx(Build_record_table 32 20 24 8)f).
{ unfold tx_rows in Fresh;inversion Fresh as[|? f1 ? r1 _ T1];subst;inversion T1 as[|? f2 ? r2 _ T2];subst;inversion T2 as[|? f3 ? r3 _ T3];subst;
inversion T3 as[|? f4 ? r4 E4 _];subst;exists f4;split;[cbn;tauto|exact E4]. }
destruct Fourth as(f & Nf & (_ & Cell) & _ & _).
change(gas_cell caller tx 32=panSem.Word(table_address f))in Cell.
rewrite Slot in Cell;injection Cell as Same.
destruct(Group f)as(Ready & Apart);[apply List.in_or_app;left;apply List.in_or_app;right;exact Nf|].
pose proof(reusable_address_unique caller hp hp outer f(proj1 Row)Ready Same)as Eq;subst f.
pose proof(Apart B0 L0 b len Own Seg)as Gap;unfold segment_apart in Gap;lia.
Qed.
 
Theorem push_vectors hp:heap_ptr_at caller hp ->forall flag tail u l,
reached receipt_prefix caller(DecCall(list_slot_name flag)One(strlit "lst_push")(receipt_list_args flag)tail)u ->
eval u(gas_load(strlit "bo")(list_slot_offset flag))=Some(ValWord l) ->
l=(if flag then stb else raw) /\vector_storage_frame u l(Words hp).
Proof.
intros H flag tail u l At Operand;pose proof dir_mapped as Mc;destruct dir_rows as(z & Path & Inv).
pose proof(cut_path_reaches _ _ _ _ _ Path)as Atz;pose proof(path_mapped _ _ _ _ Mc Atz)as Mz.
destruct(dir_heap hp H)as(Lim & _).
destruct(observed_output_floor raw_loop_parent receipt_prefix caller z receipt_rows(w2n hp)(proj2(proj2(proj2 early_store_checks)))(proj1 Mc)receipt_heap_track
(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Atz eq_refl)as(hz & Hz & Grow & _).
destruct Storage as(_ & Free & Facts & Rows & _).
destruct(rows_vectors O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Facts)rcs j raw rd stb sd rn rc sn sc Free Rows z hz Inv Atz Hz)as(Vraw & Vstb).
set(q:=DecCall(list_slot_name flag)One(strlit "lst_push")(receipt_list_args flag)tail)in *.
destruct stable_loop_routes as(Owner & _ & Marked & _ & Safe & _).
assert(Origin:forall mark,forallb(excluded_entry mark outside_transaction)(functions guestAst)=true ->
enclosing_on_spine raw_loop_parent mark outside_transaction receipt_prefix=Some(Seq raw_log_loop after_receipt_rows) ->
mark q=true ->reached(Seq raw_log_loop after_receipt_rows)z q u).
{ intros mark Closed Which Hit;destruct(enclosing_on_spine_sound raw_loop_parent mark outside_transaction Closed _ _ Which caller u _(proj1 Mc)At Hit)as(s & Prefix & Within).
destruct(path_same _ _ _ _ _ _ _ Path Prefix)as(_ & <-);exact Within. }
assert(Got:forall x,FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot u bo(list_slot_offset flag)x ->l=x).
{ intros x Bu(Dom & Cell).
pose proof(read_stored_scalar u _ _ _(gas_address_eval u _ _ _ Bu)Dom Cell)as E.
change(eval u(gas_load(strlit "bo")(list_slot_offset flag))=Some(ValWord x))in E;rewrite E in Operand;injection Operand as <-;reflexivity. }
destruct flag.
- pose proof(proj1 ProofBatch0082.QRm.exclude_stable_push)as Closed.
pose proof(Origin stable_push_mark Closed Owner eq_refl)as Within.
destruct(reach_first _ _ _ _ Within)as[(E & _)|(p & v & Edge & Next)];[discriminate E|].
inversion Edge;subst.
+ exfalso;pose proof(excluded_reach _ _ Closed _ _ _ _(child_code _ _ _ _(proj1 Mz)Edge)Safe Next)as Off;discriminate Off.
+ match goal with X:evaluate(raw_log_loop,_)=(None,_)|-_=>rename X into Loop end.
pose proof(mapped_preserved _ _ _ _ Loop Mz)as Mv.
destruct(enclosing_on_spine_sound stable_push_mark stable_push_mark outside_transaction Closed _ _ Marked
_ _ _(proj1 Mv)Next eq_refl)as(entry & Keep & Nested).
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Keep))as Ment.
pose proof(stable_root_only _ _ _(proj1 Ment)Nested eq_refl)as Eq;subst u.
destruct(Vstb _ _ Loop Keep)as(Bu & Slot & Vec);pose proof(Got stb Bu Slot);subst l.
split;[reflexivity|refine(vector_weaken _ _ _ _ _ Vec)];intros a(Hi & Off);split;[lia|exact Off].
- destruct raw_loop_receipt_path as(RawOwner & No);pose proof(proj1 raw_push_closed)as Closed.
pose proof(Origin raw_push_mark Closed RawOwner eq_refl)as Within.
destruct(reach_first _ _ _ _ Within)as[(E & _)|(p & v & Edge & Next)];[discriminate E|].
inversion Edge;subst.
+ destruct(Vraw _ _ Next eq_refl)as(Bu & Slot & Vec);pose proof(Got raw Bu Slot);subst l.
split;[reflexivity|refine(vector_weaken _ _ _ _ _ Vec)];intros a(Hi & Off);split;[lia|left;exact Off].
+ exfalso;pose proof(excluded_reach _ _ Closed _ _ _ _(child_code _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off.
Qed.
Definition word_frame(Q:footprint):heap_assertion:=Build_heap_assertion Q(fun _=>True)(fun _ _ _ _=>I).
Lemma push_slots hp:heap_ptr_at caller hp ->receipt_vector_slots caller(word_frame(Words hp)).
Proof.
intros H flag tail u l At Operand;destruct(push_vectors hp H flag tail u l At Operand)as(_ & Vec).
exact(separated_storage_slot u l _(path_mapped _ _ _ _ dir_mapped At)Vec).
Qed.
 
Lemma early_stores a e s dst v:reached receipt_prefix caller(panLang.Store a e)s ->before_leaf(panLang.Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some v ->(exists w,v=ValWord w) /\before_writes bo rcs j dst 8.
Proof.
intros At Leaf Ea Ev;pose proof dir_mapped as Mc.
pose proof(proj1(proj2(proj2 Storage)))as Facts;pose proof Facts as(Bo & _ & _ & Ix & (Rc & Rs) & _).
set(Site:=fun(q:prog 64)(u:S)=>forall a e dst v,q=panLang.Store a e ->eval u a=Some(ValWord dst) ->eval u e=Some v ->
(exists w,v=ValWord w) /\before_writes bo rcs j dst 8).
enough(Good:Site(panLang.Store a e)s)by exact(Good a e dst v eq_refl Ea Ev).
destruct early_store_checks as(Closed & Walk & Rows & _).
refine(walk_sound before_locals before_leaf late before_leaf early_stop before_effect(fun _ _=>false)receipt_prefix caller Inv0 Site(proj1 Mc)Closed
(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j)
(before_leaves O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Root be0 rcs skey fee j dir_free Facts)
(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j dir_free Facts)
_ _ receipt_prefix Walk caller(panLang.Store a e)s(reached_root _ _)(none_unstopped _ _ _ Run)
(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P)At Leaf).
{ intros p u0 f args b ls rt v0 z Bad;discriminate Bad. }
clear a e s dst v At Leaf Ea Ev;intros p s Cut At _ Inv q u In0 Mark;unfold early_stop in Cut;apply orb_true_iff in Cut as[Cut|Leaf].
{ pose proof(rows_only caller s p(proj1 Mc)At Cut)as ->;exfalso.
pose proof(excluded_reach _ _ Closed _ _ _ _(path_code _ _(proj1 Mc)_ _ At)Rows In0);congruence. }
assert(Shape:exists a e,p=panLang.Store a e)by(destruct p;try discriminate Leaf;do 2 eexists;reflexivity);destruct Shape as(a & e & ->).
assert(Here:q=panLang.Store a e /\u=s).
{ destruct(reach_first _ _ _ _ In0)as[(E & F)|(x & w & Edge & _)];[auto|inversion Edge]. }
destruct Here as(-> & ->);intros a0 e0 dst v [= <- <-] Ea Ev;clear Mark In0.
destruct Inv as(C & L).
pose proof(eq_trans(proj2(before_path start caller M0 Root _ s At)_ ltac:(left;reflexivity))Bo)as Bu.
apply orb_true_iff in Leaf as[Leaf|Leaf].
- unfold block_leaf in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x;try discriminate Leaf end.
apply andb_true_iff in Leaf as(G1 & G2);apply bool_decide_spec in G1;subst.
unfold block_offset in G2;apply existsb_exists in G2 as(c & Ic & G2);apply bool_decide_spec in G2;subst.
split;[exact(op_word s _ _ v Ev)|split;[reflexivity|left;exists c;split;[exact Ic|]]].
pose proof(eq_trans(eq_sym Ea)(gas_address_eval s(strlit "bo")bo c Bu))as X;injection X as X;exact X.
- destruct(field_site_shape caller s a e(proj1 Mc)At Leaf)as(h & -> & ->).
assert(Member:List.In(receipt_field_address h,receipt_field_source h)remaining_receipt_stores)
by(destruct h;unfold receipt_field_source;cbn[remaining_receipt_stores List.In];auto).
split;[exact(remaining_receipt_store_shape caller s _ _ v(proj1 Mc)At Member Ev)|split;[reflexivity|right;exists h]].
assert(Is:has_word s(strlit "index")(n2w j))by(unfold has_word;rewrite L by(cbn;tauto);exact Ix).
destruct(receipt_field_value h s j dst Is Ea)as(bo' & rcs' & Bo' & Cell & ->).
rewrite Bu in Bo';injection Bo' as <-.
unfold gas_cell in Cell,Rc;rewrite(proj2(proj2 C)_ Rs),Rc in Cell;injection Cell as <-;reflexivity.
Qed.
 
Lemma copied_length_word s v:reached receipt_prefix caller stable_length_write s ->eval s(Var Local(strlit "nl"))=Some v ->exists w,v=ValWord w.
Proof.
intros At Ev;pose proof(proj1 dir_mapped)as C.
destruct(receipt_parent _ _ _ _ _(proj1 stable_store_origins)C At eq_refl)as(p & x & Parent & Edge & Seen).
destruct copied_length_checks as(Closed & Check & Shape).
pose proof(spine_caller_path _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(shape_spine_sound _ _ _ _ _ _ _ _ one_word_shape Way false Shape ltac:(discriminate))as(r & Var & Sh).
destruct p;try discriminate Seen;cbn [stable_write_seq]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;[|discriminate R].
destruct(shaped_one r Sh)as(w & ->);cbn [eval]in Ev;rewrite Var in Ev;injection Ev as <-;eauto.
Qed.
 
Lemma copied_length_address hp s dst:heap_ptr_at caller hp ->reached receipt_prefix caller stable_length_write s ->
eval s(increment(strlit "stable_logs")(n2w 8))=Some(ValWord dst) ->w2n hp<=w2n dst.
Proof.
intros H At Ea;destruct(dir_heap hp H)as(Lim & Hi & A & B & C).
assert(E:w2n(n2w(w2n hp-96):word 64)=w2n hp-96)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt hp);lia).
assert(Room:w2n(n2w(w2n hp-96):word 64)+96<=w2n hp)by(rewrite E;lia).
destruct(stable_binding_pointer caller s(n2w(w2n hp-96))dir_mapped
(ex_intro _ hp(conj H(conj Room Lim)))At)as(top & Top & Lo & Cap).
rewrite(increment_eval _ _ _(n2w 8)Top)in Ea;injection Ea as <-.
rewrite frame_slot_offset;[lia|change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma copied_element_address hp s dst:heap_ptr_at caller hp ->reached receipt_prefix caller stable_element_store s ->
eval s(log_index_address(strlit "stable_lp"))=Some(ValWord dst) ->w2n hp<=w2n dst.
Proof.
intros H At Ea;destruct(dir_heap hp H)as(Lim & Hi & A & B & C);pose proof dir_mapped as M.
assert(E:w2n(n2w(w2n hp-96):word 64)=w2n hp-96)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt hp);lia).
assert(Room:w2n(n2w(w2n hp-96):word 64)+96<=w2n hp)by(rewrite E;lia).
pose proof(ex_intro _ hp(conj H(conj Room Lim)):pointer_property(above_floor(w2n(n2w(w2n hp-96):word 64)+96))caller)as Floor.
enough(Cur:exists data,stable_cursor s data /\w2n hp<=w2n data).
{ destruct Cur as(data & (i & Ptr & Ix & Bound) & Le);rewrite(log_index_value s _ data i Ptr Ix)in Ea;injection Ea as <-.
rewrite frame_slot_offset by exact Bound;lia. }
destruct stable_element_paths as(Closed & Rt & Bad & Shapes & Ex).
destruct(reached_cut _ _ _ Closed _ _ _ _(proj1 M)Rt Bad At)as(p & x & Read & Seen & Path).
pose proof(reached_selected _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map read_signature _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:read_signature p=stable_signature)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(stable_read_spine _ Eq)as(rest & -> & Off).
destruct(reach_first _ _ _ _ Path)as[(E0 & _)|(q & y & E0 & Next)];[discriminate E0|];inversion E0;subst.
match goal with V:eval x stable_ptr_read=Some ?val |- _=>
destruct(stable_buffer_read caller x _ _ val M Floor Seen V)as(data & -> & Older & Top) end.
destruct(reach_first _ _ _ _ Next)as[(E1 & _)|(q & z & E1 & R0)];[discriminate E1|];inversion E1;subst.
{ pose proof(excluded_reach _ _ Ex zero_log_index(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(path_code _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
lazymatch goal with Zero:evaluate(zero_log_index,_)=(None,?z) |- _ =>
destruct(assignment_state _ _ _ _ Zero)as(v & [= <-] & ->) end.
destruct(reach_first _ _ _ _ R0)as[(E2 & _)|(q & w & E2 & R1)];[discriminate E2|];inversion E2;subst.
- exists data;split;[|lia].
lazymatch type of R1 with reached stable_copy_loop ?st _ _=>apply(reachable_stable_cursor st s data stable_element_store)end;[exact(path_mapped _ _ _ _ M Seen)| |exact R1].
exists 0;split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|pose proof(w2n_lt data);lia]].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _ =>
pose proof(excluded_reach _ _ Ex tail st stable_element_store s
ltac:(eapply child_code;[|exact E2];exact(path_code _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.
 
Theorem prefix_store_clear hp outer src:heap_ptr_at caller hp ->storage_iterator_directory caller tx hp outer src ->
directory_store_clear caller tx outer.
Proof.
intros H Dir a e s Site At dst v Ea Ev c Word;pose proof dir_mapped as Mc.
destruct(directory_outside hp outer src H Dir c Word)as(Hi & Off).
enough(Good:(exists w,v=ValWord w) /\c<>dst)by(destruct Good as((w & ->) & Ne);exact(misses_one c dst w Ne)).
assert(Above:w2n hp<=w2n dst ->c<>dst)by(intros Le ->;lia).
destruct(before_leaf(panLang.Store a e))eqn:Leaf.
{ destruct(early_stores a e s dst v At Leaf Ea Ev)as(Val & Reg);split;[exact Val|intros ->].
pose proof(Off dst 8(or_introl Reg));lia. }
assert(In0:List.In(panLang.Store a e)(filter(fun p=>store_node p && negb(before_leaf p))(invariant_sites receipt_leaf receipt_prefix)))
by(apply filter_In;split;[exact Site|rewrite Leaf;reflexivity]).
rewrite direct_store_sites in In0.
assert(Push:forall b,pushed_store b=panLang.Store a e ->(exists w,v=ValWord w) /\c<>dst).
{ intros b Eq;pose proof At as At0;rewrite <-Eq in At0;unfold pushed_store in Eq;injection Eq as <- <-;split.
- refine(remaining_receipt_store_shape caller s _ _ v(proj1 Mc)At _ Ev);destruct b;cbn;tauto.
- exact(pushed_destination_separate b caller s _ dst(proj1 Mc)(push_slots hp H)At0 Ea c(conj Hi Off)). }
destruct In0 as[E|[E|[E|[E|[]]]]];[exact(Push false E)| | |exact(Push true E)].
- unfold stable_length_write in E;injection E as <- <-;split;[exact(copied_length_word s v At Ev)|apply Above;exact(copied_length_address hp s dst H At Ea)].
- unfold stable_element_store in E;injection E as <- <-;split;[exact(scalar_load_word _ _ _ Ev)|apply Above;exact(copied_element_address hp s dst H At Ea)].
Qed.
 
Hypothesis RawLow:w2n raw+24<=w2n tx.
Hypothesis StableLow:w2n stb+24<=w2n tx.
Theorem prefix_push_header hp:heap_ptr_at caller hp ->directory_push_header caller tx.
Proof.
intros H s At;pose proof(proj1 dir_mapped)as C.
destruct push_entry_checks as((Dc & Oc) & Rt & Rm & Bm).
destruct(reached_incoming push_entry_mark no_origin is_push_call Dc Oc receipt_prefix caller s _ C Rt Rm At Bm)
as(p & u & Seen & Edge & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold is_push_call in Name;apply bool_decide_spec in Name;subst f.
pose proof(path_code _ _ C _ _ Seen)as Cu.
assert(Push:push_command p=true)by(destruct p;cbn[Qan.calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct push_call_checks as(Closed & Safe).
pose proof(excluded_reach _ _ Closed _ _ _ _ C Safe Seen)as Only;unfold other_push in Only;rewrite Push in Only.
assert(Which:exists b,push_node b p=true).
{ destruct(raw_push_mark p)eqn:R;[exists false;exact R|destruct(stable_push_mark p)eqn:T;[exists true;exact T|discriminate Only]]. }
destruct Which as(b & Mark);destruct(push_call_sites b)as(_ & Sites);rewrite List.Forall_forall in Sites.
destruct(push_signature_site b p(Sites p(reached_selected _ _ _ _ _ C Seen Mark)))as(tail & ->).
cbn[Qan.calls_here]in Here;destruct Here as(_ & <-).
destruct(receipt_push_entry b u _ _ _ Cu Enter)as(l & Operand & _ & ->).
destruct(push_vectors hp H b tail u l Seen Operand)as(Which & (top & data & cnt & cap & Top & (V1 & V2 & V3) & Pos & Size & Hd & (End & Lim) & _)).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt top);lia).
exists l,data,(n2w cnt),(n2w cap);split;[reflexivity|split;[reflexivity|]].
split;[exact V1|split;[exact V2|split;[exact V3|split;[destruct b;subst l;assumption|]]]].
rewrite !w2n_n2w,!N.mod_small by lia;lia.
Qed.
End Directory.

 
Import QdzF.


Section Caller.
Variables bs pl rows n bo arr:word 64.
Variables (input:Basic.InputBlob)(ctxt:list(mlstring*struct_info))(s0:S)(k lower:N)(en caller cut b:S)(cells:word 64).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from QG.entry_call start lower.
Hypothesis Pairs:saved_pair_words QG.entry_call start lower.
Hypothesis Front:w2n sponge_frontier<=w2n bs.
Hypothesis En:reached QG.entry_call start tx_body en.
Hypothesis Guard:guarded_transaction_state b bo arr pl rows n bs cells en.
Hypothesis Path:reached tx_body en message_continuation caller.
Hypothesis Cache:entry_cache start caller bs arr.
Hypothesis Return:forall ws item,witness_cache_after_workspaces start ws ->
(exists hp,heap_ptr_at caller hp /\witness_storage_cache caller hp ws item) ->cache_placed caller ws bs ->message_return bs pl rows n bo arr ws item caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.


End Caller.
End QaRa.

Module QV5.
Import Qq6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import Qaw Qky QcA QmJ QaeJ Qdc QmN Qa5T Qas QY Qg1 Qah QQ QkB QnJ Qqs QN Qam Qar Qlf Qad.
Import Qcd7 QaZv QqW Qpp Qdh Qn8 Qu4 QJ Qac Qdp Qd9 Qh6 QaH.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qh5 QqC QaQ Qsu ReceiptHistoryRelocationStep QHz QaqF Qb0 Qjd Qef QaE Qaz.
Local Lemma count_row_grow {F}(s:state 64 F)hp hq r:
reusable_instance_ready s hp r ->w2n hp<=w2n hq ->reusable_instance_ready s hq r.
Proof.
intros(Base & Width & Wide & Rep)Le.
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(reusable_contents_frame s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

 
Definition iterator_move {F} low(s t:state 64 F)bs tx msg fence first:=
forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X /\
forall b len,X b len ->low<=w2n b ->forall a,contained_word b len a ->memory t a=memory s a.

Definition iterator_directory_step {F}(s t:state 64 F)tx:=
forall h top outer src,heap_ptr_at s h ->heap_ptr_at t top ->
storage_iterator_directory s tx h outer src ->
storage_iterator_directory t tx top outer src.

 
Definition iterator_reservation {F} low(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
forall h outer src,heap_ptr_at s h ->storage_iterator_directory s tx h outer src ->
storage_iterator_rows s h src (storage_iterator_segments src) ->
(forall r,List.In r src ->table_bytes r=32 ->low<=w2n(table_address r)) ->
runtime_tables_owning s bs tx msg fence first(fun b len=>base b len \/storage_iterator_segments src b len) ->
runtime_tables_owning t bs tx msg fence first(fun b len=>base b len \/storage_iterator_segments src b len) /\
owns_kept (storage_iterator_segments src) s t.

Theorem count_iterator_update {F}(s t:state 64 F)low bs pl rows n bo arr tx log buf msg fence first:
history_iterator_at low s s bs pl rows n bo arr tx log buf msg fence first ->
iterator_directory_step s t tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall h h',heap_ptr_at s h ->heap_ptr_at t h' ->w2n h<=w2n h') ->
(forall w q,live_cache t w q ->live_cache s w q) ->
iterator_reservation low s t bs pl rows n bo arr tx log buf msg fence first ->
history_iterator_at low t t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(h0 & outer & src & hp & old & fresh & warm & Ptr & Dir & Rows & Cache & Floor & Pair & Layout & Sep)
Dirs D B Grow Live Move.
set(base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(R:runtime_tables_owning s bs tx msg fence first base)by(exists hp,old,fresh,warm;exact Layout).
pose proof(tailfin_ext_runtime s s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm src h0
_ base R Layout eq_refl eq_refl eq_refl (fun r I W=>proj2(Sep r I W)) Rows Ptr)as Ext.
destruct(Move h0 outer src Ptr Dir Rows (fun r I W=>proj1(Sep r I W)) Ext)as((top & os & fs & ws & H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds) & Keep).
pose proof(Grow h0 top Ptr H)as Le.
assert(Next:storage_iterator_rows t h0 src (storage_iterator_segments src)).
{ refine(storage_iterator_rows_kept s t h0 src _ Rows D B _).
intros b len a (r & I & Width & Part) Word.
exact(Keep b len a (ex_intro _ r(conj I(conj Width Part))) Word). }
exists top,outer,src,top,os,fs,ws.
split;[exact H|split].
- exact(Dirs h0 top outer src Ptr H Dir).
- split.
+ intros r I Width;destruct(Next r I Width)as(Rd & Reg);exact(conj(count_row_grow t h0 top r Rd Le)Reg).
+ split;[intros w q Q;exact(Cache w q(Live w q Q))|split;[exact Floor|split;[exact Pair|split]]].
* do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(or_introl S)))].
intros r I;destruct(proj1 Gr r I)as(Rd & Away);split;[exact Rd|].
intros b len c k S Reg;exact(Away b len c k(or_introl S)Reg).
* intros r I Width;destruct(Sep r I Width)as(Lo & Apart);split;[exact Lo|].
intros b len c k [Owner|(m & J & Piece)] Part.
-- exact(Apart b len c k(or_introl Owner)Part).
-- pose proof(proj2(proj1 Gr m J)c k b len (or_intror(ex_intro _ r(conj I(conj Width Part)))) Piece)as E.
unfold segment_apart in *;lia.
Qed.

Lemma count_iterator_directory_frame {F}(s t:state 64 F)tx:
storage_outer_snapshot s t tx ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
(forall h h',heap_ptr_at s h ->heap_ptr_at t h' ->w2n h<=w2n h') ->
iterator_directory_step s t tx.
Proof.
intros Snap Ts Grow h top outer src H T D.
destruct(storage_iterator_directory_snapshot s t tx h outer src D Snap Ts)
as(Nm & Slot & (Ready & Shape) & Terms).
exact(conj Nm(conj Slot(conj(conj(count_row_grow t h top outer Ready (Grow h top H T))Shape)Terms))).
Qed.

Lemma count_iterator_relocation {F}(s t:state 64 F)low bs tx msg fence first log:
w2n log+journal_bytes<=low ->w2n(block_key_address bs)+64<=low ->
history_relocation_step log s t bs tx msg fence first ->iterator_move low s t bs tx msg fence first.
Proof.
intros Log Key Move X R;destruct(Move X R)as(Post & Keep);split;[exact Post|].
intros b len Owner Lo;exact(Keep b len Owner ltac:(split;lia)).
Qed.
End QV5.

Module Qasz.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qay Qbq Qbc QIq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6 Q8q Q5f Q2S.
Import QbU QaY QalL QaL QlU.


Import Q2S Qaek Qiz Qhu QV5 QaQ Qh5 Qpp QqW Qh6 Qjd QaqF.
Section Reserve.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).

Variable Y:word 64->N->Prop.
Hypothesis Incl:forall b len,O b len ->Y b len.

Lemma steady_lift W a:steady O bs log W a ->steady Y bs log W a.
Proof.
intros((b & len & R & Rest) & Out);split;[exists b,len;exact(conj(Incl b len R)Rest)|exact Out].
Qed.

Lemma scan_word_lift W c a:scan_word O bs log c W a ->scan_word Y bs log c W a.
Proof. intros[A|A];[left;exact(steady_lift W a A)|right;exact A]. Qed.

Lemma list_lift c off l data count cap:
list_facts O bs bo log c rcs j raw rd stb sd rc sc off l data count cap ->
list_facts Y bs bo log c rcs j raw rd stb sd rc sc off l data count cap.
Proof.
intros(H & A & V & L & B & E & F).
exact(conj H(conj(steady_lift _ _ A)(conj V(conj L(conj B(conj E(fun o I=>steady_lift _ _ (F o I)))))))).
Qed.

Lemma storage_lift c:
prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del c ->
prefix_storage Y item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del c.
Proof.
intros(Scr & Free & (Bo & Be & Sender & Index & (R & Sr) & F & Sf & K) &
(R1 & R2 & Sep) & (Out & Read & So & Nonzero) & Last).
split;[exact Scr|split].
- intros b len A;destruct(Free b len A)as((B & L & I & Fit) & Apart).
split;[exists B,L;exact(conj(Incl B L I)Fit)|exact Apart].
- split.
+ exact(conj Bo(conj Be(conj Sender(conj Index(conj(conj R(steady_lift _ _ Sr))(conj F(conj(steady_lift _ _ Sf)K))))))).
+ split.
* exact(conj(list_lift _ _ _ _ _ _ R1)(conj(list_lift _ _ _ _ _ _ R2)Sep)).
* split;[|intro Nz;destruct(Last Nz)as(ls & hp & S0 & A0 & B0 & H0 & Fit & Data & Low & Gap & Room & Cells);
exists ls,hp;exact(conj S0(conj A0(conj B0(conj H0(conj Fit(conj Data(conj Low(conj Gap(conj Room
(fun a I=>scan_word_lift (before_writes bo rcs j) c a (Cells a I)))))))))))].
split;[exact Out|split;[exact Read|split;[exact(steady_lift _ _ So)|]]].
intro NZ;destruct(Nonzero NZ)as(count & stride & keys & ord & (C & A) & (D & B) & (E & G) & (H & I) & M & Each).
exists count,stride,keys,ord.
split;[exact(conj C(scan_word_lift _ _ _ A))|split;[exact(conj D(scan_word_lift _ _ _ B))|]].
split;[exact(conj E(scan_word_lift _ _ _ G))|split;[exact(conj H(scan_word_lift _ _ _ I))|split;[exact M|]]].
intros i Lt;destruct(Each i Lt)as(leaf & N & L & Key).
exists leaf;exact(conj N(conj(scan_word_lift _ _ _ L)Key)).
Qed.
End Reserve.

Import QHz Qac Qky.
Section Prefix.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).

Local Abbreviation W:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from QG.entry_call start lower.
Hypothesis Pairs:saved_pair_words QG.entry_call start lower.
Hypothesis World:witness_cache_after_workspaces start ws.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.

Variable u:S.
Hypothesis Frame:state_frame cut=state_frame u.

 
Lemma count_extra (X:word 64->N->Prop):
runtime_tables_owning caller bs tx msg fence first X ->
cache_packet X ws item bs pl rows n bo arr tx log buf msg fence first u /\
forall a,steady X bs log W a ->memory u a=memory caller a.
Proof.
intros R.
set(Y:=fun b len=>O b len \/X b len).
assert(I:forall b len,O b len ->Y b len)by(intros;now left).
assert(J:runtime_tables_owning caller bs tx msg fence first Y).
{ refine(runtime_table_restriction caller bs tx msg fence first _ Y _
(runtime_combine caller bs tx msg fence first O O X _ R)).
- intros b len [A|A];[now left|right;now right].
- exact(runtime_table_restriction caller bs tx msg fence first O _ (fun b len A=>or_ind (fun H=>H)(fun H=>H) A)(proj1(proj2 P))). }
assert(L:packet_layout Y ws item bs pl rows n bo arr tx log buf fence first).
{ destruct Layout as(A & B & C & E & F & G & H & K).
exact(conj A(conj B(conj C(conj E(conj F(conj G(conj H(fun b len Z=>I b len(K b len Z))))))))). }
pose proof(storage_lift O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Y I caller Storage)as St.
pose proof(receipt_prefix_exit Y ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World L St (conj(proj1 P)(conj J(proj2(proj2 P))))Run Time)as C.
destruct(carry_data Y ws item bs pl rows n bo arr tx log buf msg fence first W caller cut u
(f_equal (@memory_globals HostMemory.HostMemory) (eq_sym Frame))
(f_equal (@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame))
(f_equal (@be 64 HostMemory.HostMemory) (eq_sym Frame)) C)as((Ix & Ry & Rest) & _ & Keep).
split.
- exact(conj Ix(conj(runtime_table_restriction u bs tx msg fence first Y X (fun b len H=>or_intror H) Ry)Rest)).
- intros a A;exact(Keep a (steady_lift X bs log Y (fun b len H=>or_intror H) W a A)).
Qed.

Lemma count_cache_back w q:live_cache u w q ->live_cache caller w q.
Proof.
destruct(count_extra O (proj1(proj2 P)))as((_ & _ & _ & C & _) & _).
intro Live;destruct(Qh6.live_cache_unique u ws item w q C Live)as(-> & ->).
exact(proj1(proj2(proj2(proj2 P)))).
Qed.

 
Hypothesis Older:forall b len,W b len ->w2n b+len<=w2n tx.

Lemma count_extra_above (X:word 64->N->Prop):
runtime_tables_owning caller bs tx msg fence first X ->
runtime_tables_owning u bs tx msg fence first X /\
forall b len,X b len ->w2n tx<=w2n b ->forall a,contained_word b len a ->
memory u a=memory caller a.
Proof.
intros R;destruct(count_extra X R)as((_ & Next & _) & Keep).
split;[exact Next|].
intros b len Owner Lo a Word.
destruct Layout as((_ & KeyEnd) & _ & _ & LogEnd & _).
apply Keep;split.
- exists b,len;exact(conj Owner(conj (N.le_trans _ _ _ LogEnd Lo)(conj (N.le_trans _ _ _ KeyEnd Lo)Word))).
- intros c width S;right;exact(N.le_trans _ _ _(Older c width S)(N.le_trans _ _ _ Lo(proj1 Word))).
Qed.

Theorem count_reserved_iterator (packet:word 64):
w2n msg+176<=w2n packet ->
iterator_reservation (w2n packet+96) caller u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Fit h outer src Ptr Dir Rows Lo R.
destruct(count_extra_above _ R)as(Next & Keep).
split;[exact Next|].
intros b len a Part Word.
refine(Keep b len(or_intror Part)_ a Word).
destruct Part as(r & InR & Width & Piece).
pose proof(reusable_segment_above_address caller h r b len(proj1(Rows r InR Width))Piece).
pose proof(Lo r InR Width).
destruct R as(hp & old & fresh & warm & _ & _ & _ & _ & Tx & Fence & _).
lia.
Qed.
End Prefix.
End Qasz.

Module Q36.
Import QaRa.
Import QkL.
Import QvU QbK Qar QbW Qdh.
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
Import Q2y Qiq Qky QcA QkG QhR Q4k Qu2 Q33 Qb6 QY QT Qah QU QZM Qap QaU Qak QQ QcZ Qto Qp6 QNg Qab Qai QjV Qaf QJ Qde Qpq Qaa QFD QaH QaQ QFu QN Qam QG Qad QsX.
Import QcJ Qcb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QX9 QTM QeF Qa5 Qcd Qbb Qbr QaV QbX Qkj Qi4 QkX QZS Qhe QhY QjM QdV Qau QaL.
Import Q6b Q5W Qdn QmJ Qh6 QhW Qhr QaJ QtX Qaz QaE Qa7 Qbv Qas Qdc QFJ Qar Qaw QaR QyN Qgy QgW Qae Qpq Qhu Q4o Qag Qiq QEY Qac.
Import QVG.
Import Qbj.
Import Qay Qbq Qbc QIq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7p Qtg QHB QHd Q06 QG0 QHC Q6Y Qbk QZ QxX ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QTY Q5G Qym Qcg QaN Q7a Q4A QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q75 Q5Y Qaaq Q8K QaaL Qaar Qabj Qaac Qab0 Qab1 QacD Qaa4 Qadj Q3C Qaej Q9n Q3N QaaM Qae6 Q8q Q5f Q2S.
Import QbU QaY QalL QaL QlU.


Import Qaek Qiz Qhu QV5 QaQ Qh5 Qpp QqW Qh6 Qjd QaqF.

Import Qasz QkB Qhr Qgy Qky.
Definition payment_packet (start caller:S) bs pl rows n bo arr tx log buf msg fence first:=
exists O ws item be0 rcs skey fee j raw rd stb sd rn rc sn sc out del,
witness_cache_after_workspaces start ws /\
packet_layout O ws item bs pl rows n bo arr tx log buf fence first /\
prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller /\
cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first caller /\
cache_record_gaps bs tx msg item /\
forall b len,prefix_writes bo rcs j raw rd stb sd rc sc b len ->w2n b+len<=w2n tx.

Section Receipt.
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from QG.entry_call start lower.
Hypothesis Pairs:saved_pair_words QG.entry_call start lower.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.

Variable u:S.
Hypothesis Frame:state_frame cut=state_frame u.


Theorem payment_packet_facts bs pl rows n bo arr tx log buf msg fence first (packet:word 64):
payment_packet start caller bs pl rows n bo arr tx log buf msg fence first ->
w2n msg+176<=w2n packet ->
QaRa.directory_push_header caller tx /\
(forall hp outer src,heap_ptr_at caller hp ->storage_iterator_directory caller tx hp outer src ->
QaRa.directory_store_clear caller tx outer) /\
transaction_fields_after_record caller tx /\
receipt_cache_owner u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
indexed_transfer_tables u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
(forall w q,live_cache u w q ->live_cache caller w q) /\
iterator_reservation (w2n packet+96) caller u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(O & ws & item & be0 & rcs & skey & fee & j & raw & rd & stb & sd & rn & rc & sn & sc & out & del &
World & Layout & Storage & P & Gaps & Older) Fit.
destruct(count_extra O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame O(proj1(proj2 P)))
as((Ix & Ry & _ & Live & Placed) & _).
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof P as(_ & (hp & _ & _ & _ & H & _) & _).
split.
{ exact(prefix_push_header O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)
start caller cut M0 Base Root Query Storage P Run
(Older raw 24 ltac:(right;left;left;split;reflexivity))
(Older stb 24 ltac:(right;right;left;split;reflexivity))hp H). }
split.
{ exact(prefix_store_clear O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)
start caller cut M0 Base Root Query Storage P Run). }
split;[exact(proj1(proj2(proj2(proj1 P))))|split].
- exists ws,item;split;[exact Gaps|split;[exact Placed|split;[exact Live|]]].
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & Incl).
exact(runtime_table_restriction u bs tx msg fence first O _ Incl Ry).
- split;[exact Ix|split].
+ exact(count_cache_back O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame).
+ exact(count_reserved_iterator O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame Older packet Fit).
Qed.
End Receipt.
End Q36.

Module Qba7.
 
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
Import QFJ QnM Qye Qac Qag QaQ Qam Qbk.
Import Qas3 QaE Qaz.
Import QdJ Qxw.
Open Scope N_scope.

 
Definition history_relocation_step {F}(log:word 64)(x y:state 64 F)bs tx msg fence first :=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->
runtime_tables_owning y bs tx msg fence first owns /\
forall b len,owns b len ->True ->
forall p,(contained_word b len p /\w2n p+8<=w2n bs) ->memory y p=memory x p.

Lemma history_relocation_data {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
history_relocation_step log x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(owning_data_same x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.

Lemma history_relocation_frame {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:
state_frame y=state_frame x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intro E;exact(history_relocation_data log x y bs tx msg fence first (f_equal (@memory_globals _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)).
Qed.

Lemma history_relocation_trans {F}(log:word 64)(s x y:state 64 F)bs tx msg fence first:
history_relocation_step log s x bs tx msg fence first ->history_relocation_step log x y bs tx msg fence first ->
history_relocation_step log s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx & X);destruct(B owns Rx)as(Ry & Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.

Definition history_transfer_step {F}(log:word 64)(s t:state 64 F)bs tx msg fence first :=
covered_step s t tx msg /\history_relocation_step log s t bs tx msg fence first.

Lemma history_transfer_data {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(covered_data s t tx msg D A B)(history_relocation_data log s t bs tx msg fence first D A B)).
Qed.

Lemma history_transfer_trans {F}(log:word 64)(s x t:state 64 F)bs tx msg fence first:
history_transfer_step log s x bs tx msg fence first ->history_transfer_step log x t bs tx msg fence first ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros(C & R)(E & S);exact(conj(covered_trans s x t tx msg C E)(history_relocation_trans log s x t bs tx msg fence first R S)).
Qed.
End Qba7.

Module Qcpb.
 
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qaw QxX Qdc QY QT QAf QU QnM QaE Qfw QQ QgW QRU QJn Qab Qbd QJ QhW QbK Qhu Q1b Qhq QT6 QaH QBQ QML Qam Qar QaJ Qad Qgy QyN QaR Qb0 Qae.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.


Import QdJ Qxw.
Import Qba7.
Lemma history_relocation_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X R RX)as Tables.
assert(J:O log journal_bytes).
{ left;unfold base;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
split.
- apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(reserved_tables_across_journal s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I _ p [W Below].
destruct RX as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_ & _ & End);unfold contained_word in W;apply Write;lia.
Qed.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Import QdJ Qxw.
Import Qba7.
Local Opaque evaluate.
Theorem history_relocation_commit_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
(forall z hp row key,has_word s(strlit "key")key ->reached jset s (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->
runtime_set_key z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:table_bytes row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(table_address row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(history_relocation_trans log s z t bs tx msg fence first _ (history_relocation_trans log z last t bs tx msg fence first _
(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+ destruct(owning_supported_set z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) (proj1 W)).
+ destruct(owning_heap_read_set false z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) (proj1 W)).
Qed.
End Qcpb.

Module QdzG.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qaw QSh QxX Qdc QY QT QMw QaE Qfw QQ QgW QRU Qab Qbd QJ QhW QbK Qhu QbdD QaCa QaH QML Qar QaJ Qad Qgy QyN QaR Qb0.
Import ReceiptHistoryRelocationStep QWj.
Import QdJ Qxw.
Import Qba7.
Import Qcpb.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem history_relocation_jdel {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(history_relocation_data log s t bs tx msg fence first Early Domain Byte).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:truncate_row z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 32=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(history_relocation_trans log s z t bs tx msg fence first
(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)
(history_relocation_trans log z last t bs tx msg fence first _ (history_relocation_frame log last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
destruct(reserved_linked_delete z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_outer_row (table_address row) value O (fun b len I=>or_introl I)
Group Member Slot M T Eval)as(Post & Saved & _).
+ intros _ h r H Bind ReadyR.
destruct Bind as((_ & Cell) & _ & _).
change(gas_cell z tx 32=Word(table_address r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(reusable_address_unique z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+ split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p (or_intror I) (proj1 W)).
Qed.
End QdzG.

Module QdzH.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qaw QfB Qbp Qas3 QbjQ QM9 QY QT Qbvv QaJP Qanh QU Qay QcP QbbN QQ Qa7 QcM QeJ Qab QeL QOF Qaf Qan QasV QJ QbdK QhW Qag QbK QaH QML QN Qam Qar Qaz Qbv QaJ Qpg Qad QaX Qgy Qao QyN QaR Qw7 Qb0.
Import QxX Qdc Qhu QauQ QJn QgW.
Import ReceiptHistoryRelocationStep.
Import QdJ Qxw.
Import Qba7.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](QcM.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Lemma marked_links {F}(s:state 64 F)tx:
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->remaining_links s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.

Theorem history_clear_prefix_effects {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
covered_step en caller tx msg /\history_relocation_step log en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg /\history_relocation_step log en s bs tx msg fence first).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Cov & Rel);split.
- exact(covered_trans en s t tx msg Cov (covered_data s t tx msg Data Dom Byte)).
- exact(history_relocation_trans log en s t bs tx msg fence first Rel (history_relocation_data log s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(covered_data en en tx msg eq_refl eq_refl eq_refl)(history_relocation_frame log en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(owning_supported_set z t bs pl rows n bo arr tx log builder msg fence first O
transaction_fields storage_mark_row row hp key (n2w 1) ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi
Query (path_mapped _ _ _ _ Map Entered) T K V Run)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0 (or_intror I) (proj1 W)). }
exact(covered_set z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key (n2w 1) ret
Tables MemberMark Field Selected Ptr Align Hi Query (path_mapped _ _ _ _ Map Entered) T K V Run (marked_links z tx Links)).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "sk_make") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
pose proof(owning_storage_key_frame z t bs tx msg fence first O Group (or_introl Buffer)
(proj1 Order)(proj2 Order) Names Domain Byte Words)as Post.
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 (W & Below);apply Words;left;pose proof(proj1 Order);lia. }
apply(covered_frame z t tx msg hp hp Ptr Stop (N.le_refl _) Domain Byte (marked_links z tx Links)).
exact(record_frame_owned z t bs pl rows n bo arr tx log builder msg fence first hp (block_key_address bs) 64
Tables Next Ptr Buffer (proj2 Order) Domain Byte Writes).
Qed.
End QdzH.

Module QbYi.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QaN4 QbCD Qas3 QY QT QaJP QaE QQ Qa7 QOF QhW Qac Qag QaH Qaz QaSP Qbv QaJ Qgy QyN QaR Qw7.
Import QajI QxX Qa5S QSh QaxB.
Import ReceiptHistoryRelocationStep QcoB QcDR.
Import QdJ Qxw.
Import Qba7.
Import QdzG.
Import QdzH.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Theorem history_covered_destroy_storage {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(history_transfer_data log en t bs tx msg fence first Early Domain Byte).
- destruct(indexed_storage_clear_reached_call_with_message en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(history_transfer_trans log en caller t bs tx msg fence first _ (history_transfer_trans log caller z t bs tx msg fence first _
(history_transfer_trans log z last t bs tx msg fence first _ (history_transfer_data log last t bs tx msg fence first (f_equal (@memory_globals F) Exit)
(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit))))).
+ exact(history_clear_prefix_effects en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity)).
+ exact(history_transfer_data log caller z bs tx msg fence first (f_equal (@memory_globals F) Entry)
(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry)).
+ exact(conj(covered_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)
(history_relocation_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End QbYi.

Module QcEK.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbp QaTJ Qbsa Qas3 QY QT Qa1S QU QaE QQ Qa7 Qab QOF QJ QhW Qac Qag QdK Qay4 QaRI QaH QBQ QN Qar Qaz Qbv QaJ Qad Qgy QyN QaR Qw7.
Import QajI QxX Qa5S QSh QaxB.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy QWj.
Import QdJ Qxw.
Import Qba7.
Import Qcpb.
Import QbYi.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Theorem history_covered_modify_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (history_transfer_trans log en u v bs tx msg fence first Cov (history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(conj(covered_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
(history_relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End QcEK.

Module QcEL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qaw QaQ QjH QSh Qdc QbmI QP8 QY QT QAf Qzs QU QaE QaD QQ QgW QRU Qab Qbd QJ QhW Qg6 Qac Qag QbK Qhu Qhq QT6 QaH QML QbGY Qam Qar QaJ Qad Qgy QyN QaR Qb0.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import QtX QaQQ Qbsk Qcbi Qcbh.

Theorem reserved_count_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
has_word en(strlit "addr")ca ->reserved_address_key s bs tx msg fence first ca ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
ReceiptHistoryRelocationStep.history_relocation_step log s t bs tx msg fence first /\
Qba7.history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
pose proof(modify_state_commit_journal_key en s ca (proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold has_word in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:preserves_reservations s z bs tx msg fence first).
{ intros X RX;refine(proj1(relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(reserved_address_key_row z bs tx msg fence first ca account_row stop row
(reserved_address_key_keep s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(SetFrame:forall X,runtime_tables_owning z bs tx msg fence first X ->
runtime_tables_owning last bs tx msg fence first X /\
forall b len a,X b len ->contained_word b len a ->memory last a=memory z a).
{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key z (table_address row) ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(resident_tx_tables z last bs tx msg fence first account_row (table_address row) ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post & Keep & _).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros b len a I W;exact(Keep b len a (or_intror I) W). }
split.
- refine(ReceiptHistoryRelocationStep.history_relocation_trans log s z t bs tx msg fence first _
(ReceiptHistoryRelocationStep.history_relocation_trans log z last t bs tx msg fence first _
(ReceiptHistoryRelocationStep.history_relocation_frame log last t _ _ _ _ _ End))).
+ refine(QWj.history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
* rewrite Names,!FLOOKUP_UPDATE;reflexivity.
* rewrite Names,!FLOOKUP_UPDATE;reflexivity.
* intros addr Low Away;exact(Write addr(or_introl Low)Away).
+ intros X RX;destruct(SetFrame X RX)as(Post & Keep);split;[exact Post|].
intros b len I _ a W;exact(Keep b len a I W).
- refine(Qba7.history_relocation_trans log s z t bs tx msg fence first _
(Qba7.history_relocation_trans log z last t bs tx msg fence first _
(Qba7.history_relocation_frame log last t _ _ _ _ _ End))).
+ refine(Qcpb.history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
* rewrite Names,!FLOOKUP_UPDATE;reflexivity.
* rewrite Names,!FLOOKUP_UPDATE;reflexivity.
* intros addr Low Away;exact(Write addr(or_introl Low)Away).
+ intros X RX;destruct(SetFrame X RX)as(Post & Keep);split;[exact Post|].
intros b len I _ a W;exact(Keep b len a I (proj1 W)).
Qed.
End QcEL.

Module QcZU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbp QaTJ Qbsa Qas3 QY QT Qa1S QU QaE QQ Qa7 Qab QOF QJ QhW Qac Qag QdK Qay4 QaRI QaH QBQ QN Qar Qaz Qbv QaJ Qad Qgy QyN QaR Qw7.
Import QajI QxX Qa5S QSh QaxB.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy QWj.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Import QtX Qbpm QcEL.


Definition count_move {F} log (s t:state 64 F)bs tx msg fence first:=
history_relocation_step log s t bs tx msg fence first /\
Qba7.history_relocation_step log s t bs tx msg fence first.
Lemma count_move_trans {F} log (s u t:state 64 F)bs tx msg fence first:
count_move log s u bs tx msg fence first ->count_move log u t bs tx msg fence first ->
count_move log s t bs tx msg fence first.
Proof.
intros (H & L)(H' & L');split.
- exact(history_relocation_trans log s u t bs tx msg fence first H H').
- exact(Qba7.history_relocation_trans log s u t bs tx msg fence first L L').
Qed.
Lemma count_move_data {F} log (s t:state 64 F)bs tx msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->count_move log s t bs tx msg fence first.
Proof.
intros D M B;split.
- exact(history_relocation_data log s t bs tx msg fence first D M B).
- exact(Qba7.history_relocation_data log s t bs tx msg fence first D M B).
Qed.

Theorem reserved_count_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
forall ca,has_word en(strlit "addr")ca ->reserved_address_key en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
count_move log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap ca Addr Res Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
count_move log en st bs tx msg fence first).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (count_move_trans log en u v bs tx msg fence first Cov (count_move_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(AtKey:reserved_address_key u bs tx msg fence first ca).
{ refine(reserved_address_key_keep en u _ _ _ _ _ _ _ Res).
intros X RX;exact(proj1(proj1 Cov X RX)). }
destruct(reserved_address_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (count_move_trans log en u v bs tx msg fence first Cov _))))).
exact(reserved_count_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (count_move_trans log en u v bs tx msg fence first Cov _))))).
split.
exact(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)).
exact(proj2(QbYi.history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (count_move_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End QcZU.

Module Qcpc.
 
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
Import Qk6 Qaw QR4 QhW QaAR Qdc QSi QT QU Qap Qja QcZ Qye Qai QJ Qg6 QaHo Qpq Qaa Qbi QaH QaQ QN QG Qbk QsX.
Import QdJ Qxw.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem transfer_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
(runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\read_indexes s bs tx) ->
forall X,runtime_tables_owning s bs tx msg fence first X ->frozen X (low_spot start) s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O (low_spot start) s t).
{ destruct Query as[Separated|(TxKey & BlockKey)].
- assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(QaAR.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM (proj2 Ix) Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2 Ix) L)as(Tx & Bl).
exact(proj2(proj2(tri_account_tables_k (low_spot start) input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _) RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O (low_spot start) s t).
{ refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning u bs tx msg fence first O /\frozen O (low_spot start) s u)
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl))) _ _ _ _ Run).
- intros u v E (R & A & Fz);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(preserve_reservations_frame u v bs tx msg fence first E O A)(frozen_frame O (low_spot start) s u v E Fz)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (R & A & Fz) Fr;split.
+ exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ split;[exact(owning_heap_frame u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u (low_spot start) bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad (R & A & Fz) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key (table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) R O A BsR TxR MsgR P88)
as(Post & Own & Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a (Lo & b & len & R & C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R) C)].
Qed.
End Qcpc.

Module Qanv.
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
Import Qk6 Qy9 Qaw QpU Qa69 Qa7h Qdc Qas QT QU QaFH Qap Qak QLt QLD Qja Qsf QQ QcZ Qa7 Qab Qai QJ QhW Qg6 Qac Qamb QbIm Qaa QaH QaQ QN QG Qaz Qao QsX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qbp QaTJ Qbsa Qas3 QY QT Qa1S QU QaE QQ Qa7 Qab QOF QJ QhW Qac Qag QdK Qay4 QaRI QaH QBQ QN Qar Qaz Qbv QaJ Qad Qgy QyN QaR Qw7.
Import QajI QxX Qa5S QSh QaxB.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy QWj.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Import QanV Qced Qhr Qhu Qam QaY.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(function_body guestFn_get_account).

Import QcZU Qzs QtX QbMn QaHo Qrf.


Definition count_address (s:S) bs tx msg fence first addr :=
separated_block_account_key bs addr \/reserved_address_key s bs tx msg fence first addr.

Definition count_set_keys (en:S) tx:=
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) .

Definition count_helper (en:S) body bs pl rows n bo arr:=
exists tx log buf msg fence first,
indexed_transfer_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
storage_key_order bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
w2n log+journal_bytes<=w2n bo /\w2n(block_key_address bs)+64<=w2n bo /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
(body=commit ->exists key,has_word en(strlit "addr")key /\count_address en bs tx msg fence first key) /\
(body=lookup ->exists key,has_word en(strlit "addr")key /\count_address en bs tx msg fence first key).

Lemma count_mutation (start s t:S) bs pl rows n bo arr tx log buf msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
w2n log+journal_bytes<=w2n bo ->w2n(block_key_address bs)+64<=w2n bo ->
ReceiptHistoryRelocationStep.history_relocation_step log s t bs tx msg fence first ->
Qba7.history_relocation_step log s t bs tx msg fence first ->
count_account_exit start s t bs pl rows n bo arr.
Proof.
intros R Log Key Hi Lo.
exists tx,log,buf,msg,fence,first;split;[exact R|split;[exact Log|split;[exact Key|]]].
intros X RX;split;[exact(proj1(Hi X RX))|].
intros b len p Own A [Above|(Below & _)].
- exact(proj2(Hi X RX)b len Own Above p A).
- exact(proj2(Lo X RX)b len Own Logic.I p (conj A Below)).
Qed.

Theorem count_helper_exit input ctxt s0 k lower (s t:S) body ret bs pl rows n bo arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
mapped s ->(body=lookup ->reached QG.entry_call start lookup s) ->
List.In body [clear_storage;lookup;commit] ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->count_helper s body bs pl rows n bo arr ->
count_account_exit start s t bs pl rows n bo arr.
Proof.
intros D start U P Ms Origin Kind Run Time
(tx & log & buf & msg & fence & first & (RM & Reads & Fields & Links) & Order & Key & Front &
Before & After & LogBo & KeyBo & Log & Cap & Supported & Query).
destruct Kind as[<-|[<-|[<-|[]]]].
- refine(count_mutation start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo _ _).
+ exact(proj2(ReceiptHistoryCoveredDestroy.history_covered_destroy_storage s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Run)).
+ exact(proj2(QbYi.history_covered_destroy_storage s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Run)).
- pose proof(Origin eq_refl)as Site.
destruct(Query eq_refl)as(addr & Addr & Lookup).
set(builder:=BuilderKeyBuffer buf).
assert(Ix:indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first)
by exact(conj RM(conj Reads(conj Fields Links))).
assert(Q:receipt_query s bs tx addr).
{ destruct Lookup as[L|R];[now left|right;exact(reserved_address_key_reads s bs tx msg fence first addr R Reads)]. }
exists tx,log,buf,msg,fence,first;split;[exact RM|split;[exact LogBo|split;[exact KeyBo|]]].
intros X RX;split.
{ destruct Lookup as[L|R].
- exact(proj1(getter_relocation input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr
D Site U P Run Time Front Addr L Ix X RX)).
- destruct(reserved_account_frames input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret
D Site U P Ix Addr R Front Run Time)as(_ & Rel & _).
exact(proj1(Rel X RX)). }
intros b len a I W [(High & _)|(_ & Low)].
+ refine(Qcee.transfer_getter_tracked input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Run Time Front addr Q Addr (conj RM Reads) X RX a _).
split;[unfold contained_word in W;lia|exists b,len;exact(conj I W)].
+ refine(Qcpc.transfer_getter_tracked input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Run Time Front addr Q Addr (conj RM Reads) X RX a _).
split;[exact Low|exists b,len;exact(conj I W)].
- destruct(Supported eq_refl)as(ca & Addr & [Sep|ResKey]).
+ assert(Keys:count_set_keys s tx).
{ intros u z hp row key Visit Arg _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key s u ca (proj1 Ms) Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold has_word in Arg;rewrite Exact in Arg;now injection Arg).
destruct Order as(Lo & Hi);subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
refine(count_mutation start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo _ _).
* exact(proj2(Qced.history_covered_modify_commit s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Keys Run)).
* exact(proj2(QcEK.history_covered_modify_commit s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Keys Run)).
+ destruct(reserved_count_commit s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap ca Addr ResKey Run)as(Hi & Lo).
exact(count_mutation start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo Hi Lo).
Qed.
End Qanv.

Module QcEM.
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
Import Qk6 QaJS QR4 QbHo QT QU Qap Qak Qrf Qja QQ QcZ Qab Qai QJ Qpq Qaa Qbi QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qk6 Qaw QaN4 Qas3 Qclf Qa3 QT QU Qay Qap Qcx QbR Qrf Qja QaD Qa2 Qgh Qai QgV Qbd Qaf QJ QhW QbK Qcg Q8c QaH QN Qhr Qar QG QaJ Qad Qbe QaR Qb0.
Import QaAR QaHo QV5 Qa5R QaOU Qbr3 QcQV QaDU Qsu QY Qam.
Local Abbreviation account:=(function_body guestFn_get_account).
Local Example account_heap_checked:check_marks [] account=true /\writes_other_heap account=true /\
excludes_site mem_init_mark after_memory_init account=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem count_getter_query input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
(runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\ read_indexes s bs tx) ->
query_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey & BlockKey)].
{ assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(QaAR.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key (proj1 Ix) (proj2 Ix) Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2 Ix) L)as(Tx & Bl).
exact(account_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Tx Bl Ka (proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(query_effect bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(query_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl) _ _ _ _ Run).
- intros u v E A;exact(query_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(query_frame bs pl rows n bo arr tx log builder msg fence first u v (proj1 A) E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next (proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(query_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(query_heap_words bs pl rows n bo arr tx log builder msg fence first u v hp (proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(query_trans bs pl rows n bo arr tx log builder msg fence first s en last A
(resident_query_effect input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit At) U P Opt ltac:(lia) Sponge key
(table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.

Theorem count_iterator_getter input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
(runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\ read_indexes s bs tx) ->
iterator_directory_step s t tx.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct(count_getter_query input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Query Ka Ix)as(Rt & Dom & Byte & Fields & Keep).
destruct Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct account_heap_checked as(Marks & Pure & No).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as C.
intros hp top outer src H T Dir.
pose proof Dir as(_ & (_ & Field) & Row & _).
destruct(proj1 Ix)as(h & _ & _ & _ & P0 & _ & Hi & _).
unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-.
destruct(returning_marked_heap_floor account s t (w2n hp) ret C Marks Pure No
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Run)as(last & Pt & Le & _).
refine(count_iterator_directory_frame s t tx (conj Dom(conj Byte _)) Ts _ hp top outer src H T Dir).
- split;[apply Fields;right;left;reflexivity|].
intros h1 r Ready F0 b len a Part W.
rewrite Field in F0;injection F0 as E.
pose proof(reusable_address_unique s hp h1 outer r (proj1 Row) Ready E)as Id;subst r.
exact(Keep hp H 32 outer ltac:(right;left;reflexivity) Field Row b len a Part W).
- intros p q A B;unfold heap_ptr_at in A,B,Pt;rewrite H in A;rewrite Pt in B;injection A as <-;injection B as <-;exact Le.
Qed.
End QcEM.

Module QdzI.
Import Qsu QaDU Qar QZ Qbi QaAL QaqP Qkq QbVP Qbs Qbg QaX Qd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qaw QfB Qbp Qas3 QbjQ QM9 QY QT Qbvv QaJP Qanh QU Qay QcP QbbN QQ Qa7 QcM QeJ Qab QeL QOF Qaf Qan QasV QJ QbdK QhW Qag QbK QaH QML QN Qam Qar Qaz Qbv QaJ Qpg Qad QaX Qgy Qao QyN QaR Qw7 Qb0.
Import QxX Qdc Qhu QauQ QJn QgW.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](QcM.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem count_clear_outer {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
transaction_outer_words en caller tx.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>transaction_outer_words en s tx).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Cell & Keep).
assert(E:memory t=memory s)by exact(f_equal fst Data).
split;[unfold gas_cell in *;now rewrite E|].
intros h src R0 F0 b len a Part W;rewrite E;exact(Keep h src R0 F0 b len a Part W). }
assert(Seed:P en)by exact(proj2(proj2(storage_outer_snapshot_start en tx))).
set(peer:=Build_record_table 32 20 24 8).
assert(OuterMember:List.In peer tx_rows)by(right;right;right;left;reflexivity).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
refine(transaction_outer_trans en z t tx (Same s z eq_refl eq_refl eq_refl Live)
(Qbs.reached_domain _ _ _ _ Entered)
(Qbg.reached_byte_order _ _ _ _ Entered) _).
destruct(Links peer OuterMember)as(h0 & other & Heap & Other & Row).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
change(gas_cell z tx 32=Word(table_address other))in Other.
destruct(returning_transaction_set_keeps_linked_fields z t bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row row key (n2w 1) ret Tables MemberMark Field Selected Ptr Align Hi Query
(path_mapped _ _ _ _ Map Entered)T K V Run)as(_ & Cells & _).
split;[apply Cells;lia|].
intros h1 src R0 F0 c len a Seg W.
rewrite Other in F0;injection F0 as Eq.
pose proof(reusable_address_unique z hp h1 other src (proj1 Row) R0 Eq)as Id;subst src.
pose proof(runtime_transaction_rows_apart z bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row peer row other Tables Ptr MemberMark OuterMember ltac:(discriminate)
Field (proj1 Selected) Other (proj1 Row))as Apart.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments z hp _ _ _ _ Contents Base Wide c len Seg)as(Low & Len & Top).
exact(reusable_set_segment z t hp row key (n2w 1) ret (proj1 Selected)Ptr Hi (path_mapped _ _ _ _ Map Entered)
T K V Run c len a Low Len Top((proj1(apart_as_segments _ _))Apart c len Seg)W).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "sk_make") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
refine(transaction_outer_trans en z t tx (Same s z eq_refl eq_refl eq_refl Live)
(Qbs.reached_domain _ _ _ _ Entered)
(Qbg.reached_byte_order _ _ _ _ Entered) _).
destruct(Links peer OuterMember)as(h0 & other & Heap & Other & Row).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
change(gas_cell z tx 32=Word(table_address other))in Other.
pose proof(Ordered peer _ OuterMember Other)as Low.
pose proof(proj2 Order)as End.
split.
{ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by (pose proof(w2n_lt first);lia);lia. }
intros h1 src R0 F0 c len a Seg W.
rewrite Other in F0;injection F0 as Eq.
pose proof(reusable_address_unique z hp h1 other src (proj1 Row) R0 Eq)as Id;subst src.
pose proof(earlier_region_apart z hp other (block_key_address bs) 64 Row ltac:(lia)
(block_key_address bs) 64 c len (conj eq_refl eq_refl) Seg)as Apart.
apply Words;unfold contained_word in W;unfold segment_apart in Apart;lia.
Qed.
End QdzI.

Module QdzJ.
Import QV5 QqW Qb9E.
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
Import Qai0 Qagf Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgc Q6s Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamN QUw Qve Qdg Qg4.
Import Qatt QajC QadY.
Import QTL QNq QuF.
Import QqG QqN Qa9 QgS Qare.
Import Permutation.
Import Qarf Qakh Qdt Qdw.
Import Qacr QalB Qef QcE.
Import lemmas.
Import Qeb QYI QoY Qdt Qcf.
Import Qhq Qfw QaE QafP Qb2 QY QaG.

Import Qws.
Import QAA Qb0 QXP Qj1 QkO.
Import QoG Qof QlK QZI QQN Qjq.
Import Qaki Qht Qd1 QAy Qg2 QaN Qab.
Import QaCa QiX Qag.
Import Qb9E Qtc Qh4.
Import QaAL Qcwg Qrh Qqg QfL Qah.
Theorem count_iterator_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall tab,leaf_table_slot s tx 32 tab ->w2n tx+72<=w2n tab /\has_word s(strlit "t")tab) ->
mapped s ->has_word s(strlit "key")addr ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
iterator_directory_step s t tx.
Proof.
intros Tables Lo Hi J Cap Field M K Run hp top outer prior H Pt (Ts & (Valid & Slot) & R & Owned).
destruct(Field _ (conj Valid Slot))as(Order & T).
assert(JL:w2n log+journal_bytes<=w2n(table_address outer))by lia.
destruct(journal_remove_registered_table s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap
(journal_before_linked_row s hp log outer R JL) M T K ltac:(intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact R)Owned Run)
as(next0 & P0 & Al & Fit & Row & Own & Index).
unfold heap_ptr_at in Pt,P0;rewrite Pt in P0;injection P0 as <-.
pose proof(row_segments_below s hp outer(table_address outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite frame_slot_offset by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ri:truncate_row en next outer).
{ apply(raise_row_bound en hp next outer);[|lia];apply(truncate_row_segments s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(row_segments_below s hp outer b len R Seg).
pose proof(journal_before_linked_row s hp log outer R JL log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(runtime_delete_writes en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(state_frame t)x=memory s x);rewrite Exit;transitivity(memory en x).
+ apply Writes;intros(b & len & Seg & Start & Finish).
pose proof(earlier_region_apart s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold segment_apart in Apart;destruct Apart;lia.
+ apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(SlotT:leaf_table_slot t tx 32(table_address outer)).
{ split;[rewrite Dom;exact Valid|unfold gas_cell in *;change(memory t x=panSem.Word(table_address outer));rewrite Word;exact Slot]. }
refine(conj _(conj SlotT(conj Row Own))).
rewrite(run_keeps_key _ _ (proj1 message_transaction_pointer)(function_body guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
Qed.
End QdzJ.

Module QbYj.
Import QdzI.
Import QV5 QdzJ Qsu QqW QaDU QMw Qbs Qbg Qab QJ QaY Qag Qad QU QaD QaX QZ QY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import QaN4 QbCD Qas3 QY QT QaJP QaE QQ Qa7 QOF QhW Qac Qag QaH Qaz QaSP Qbv QaJ Qgy QyN QaR Qw7.
Import QajI QxX Qa5S QSh QaxB.
Import ReceiptHistoryRelocationStep QcoB QcDR.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Lemma iterator_data {F}(s t:state 64 F)tx:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
iterator_directory_step s t tx.
Proof.
intros Data D B h top outer src H T Dir.
assert(E:globals t=globals s)by exact(f_equal snd Data).
unfold heap_ptr_at in T,H;rewrite E,H in T;injection T as <-.
refine(storage_iterator_directory_snapshot s t tx h outer src Dir _ _).
- split;[exact D|split;[exact B|]].
assert(Same:memory t=memory s)by exact(f_equal fst Data).
split;[unfold gas_cell;now rewrite Same|intros p x Ready Field b len a Part W;now rewrite Same].
- rewrite E;exact(proj1 Dir).
Qed.

Theorem count_iterator_destroy {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
iterator_directory_step en t tx.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(iterator_data en t tx Early Domain Byte).
- destruct(indexed_storage_clear_reached_call_with_message en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(clear_storage_delete_operands en z tx (proj1 Map) Seen Ts)as(tab & addr & _ & Field & Target & K).
assert(Del:iterator_directory_step z last tx).
{ refine(count_iterator_delete z last bs pl rows n bo arr tx log builder msg fence first addr value
TablesZ Before After J C _ (path_mapped _ _ _ _ Map Seen) K Eval).
intros x (_ & Val);split.
- exact(OrderedZ (Build_record_table 32 20 24 8) x ltac:(right;right;right;left;reflexivity) Val).
- rewrite Outer,Field in Val;injection Val as <-;exact Target. }
destruct(proj1(history_clear_prefix_effects en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity))hp Ptr)as(h & H & Grow & _).
assert(Hz:heap_ptr_at z h)by(change(heap_ptr_at(state_frame z)h);rewrite Entry;exact H).
intros h0 top outer src Hp Top Dir.
assert(Hl:heap_ptr_at last top).
{ change(heap_ptr_at(state_frame t)top)in Top;rewrite Exit in Top;exact Top. }
refine(iterator_data last t tx (f_equal (@memory_globals F) Exit)
(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit) top top outer src Hl Top
(Del h top outer src Hz Hl _)).
unfold heap_ptr_at in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
destruct TablesZ as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tz & _).
refine(count_iterator_directory_frame en z tx _ Tz _ hp h outer src Ptr Hz Dir).
+ exact(storage_outer_snapshot_frame en caller z tx Entry
(conj(Qbs.reached_domain _ _ _ _ At)
(conj(Qbg.reached_byte_order _ _ _ _ At)(count_clear_outer en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity))))).
+ intros p q P0 Q0;unfold heap_ptr_at in P0,Q0,Hz;rewrite Ptr in P0;rewrite Hz in Q0;injection P0 as <-;injection Q0 as <-;exact Grow.
Qed.
End QbYj.

Module Qcpd.
Import QV5 QbYj QaDU Qsu QaqP Qkq Qj3 QZ Qbi Qht Qtc Qd1 QaD QqW Qam.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qaw QaN4 Qas3 QbjQ QY QT QAf QU QaE QQ QgW QRU Qab Qbd QJ QhW Qag QbK Qhq QT6 QaH QBQ QML Qar QaJ Qad Qgy QyN QaR Qb0.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.

Local Definition outer_row:=Build_record_table 32 20 24 8.

Lemma iterator_chain {F}(s u t:state 64 F)tx hp:
heap_ptr_at u hp ->iterator_directory_step s u tx ->iterator_directory_step u t tx ->
iterator_directory_step s t tx.
Proof. intros H A B h top outer src P Q D;exact(B hp top outer src H Q (A h hp outer src P H D)). Qed.

Lemma iterator_peer_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->spec<>outer_row ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
iterator_directory_step s t tx.
Proof.
intros R Member Diff Slot M T K V Run.
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec tab R Member Slot)as(hp & row & Hp & Hi & Address & _ & Ready & Apart);subst tab.
pose proof R as(h & old & fresh & warm & Ptr & Al & _ & _ & Tx & Fence & Msg & First & _ & Ts & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(setter_layout_globals s t hp ret M Hp Al Hi Run)as(Keys & stop & Stop & _ & Grow & _).
assert(TxR:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)
by(left;right;split;reflexivity).
destruct(Bounds tx 72 TxR)as(Low & Len & Top).
pose proof(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run)as W.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(count_iterator_directory_frame s t tx (conj D(conj B _)) _ _).
- split.
+ unfold gas_cell;apply(W tx 72 _ Low Len Top ((proj1(apart_as_segments _ _))Apart tx 72 TxR)).
unfold contained_word;rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia.
+ intros h1 src R0 F0 b len a Part WordAt.
assert(O:List.In outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
outer_row (table_address src) R O F0)as(h2 & other & H & _ & E & _ & A & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof(reusable_address_unique s hp h1 other src A R0 E)as Id;subst other.
pose proof(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec outer_row row src R Hp Member O Diff Slot Ready F0 A)as Sep.
destruct A as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Part)as(L & Size & Bound).
exact(W b len a L Size Bound ((proj1(apart_as_segments _ _))Sep b len Part)WordAt).
- rewrite Keys;[exact Ts|right;left;reflexivity].
- intros p q P Q;unfold heap_ptr_at in P,Q,Stop;rewrite Hp in P;rewrite Stop in Q;injection P as <-;injection Q as <-;exact Grow.
Qed.

Theorem count_iterator_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
iterator_directory_step s t tx.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Prefix:iterator_directory_step s z tx).
{ intros h top outer src H Q Dir.
unfold heap_ptr_at in H,Q;rewrite Ptr in H;rewrite Stop in Q;injection H as <-;injection Q as <-.
pose proof Dir as(_ & (_ & Field0) & Row & _).
assert(O:List.In outer_row tx_rows)by(right;right;right;left;reflexivity).
assert(L:w2n log+journal_bytes<=w2n(table_address outer))
by (pose proof(Floor outer_row _ O Field0);lia).
refine(count_iterator_directory_frame s z tx (conj Domain(conj Byte _)) _ _ hp stop outer src Ptr Stop Dir).
- split;[apply Cells;lia|].
intros h1 r Ready F0 b len a Part W.
rewrite Field0 in F0;injection F0 as E.
pose proof(reusable_address_unique s hp h1 outer r (proj1 Row) Ready E)as Id;subst r.
pose proof(row_segments_below s hp outer b len Row Part).
pose proof(journal_before_linked_row s hp log outer Row L log journal_bytes b len(conj eq_refl eq_refl)Part).
apply Write;unfold contained_word in W;unfold segment_apart in *;[left;lia|lia].
- rewrite Names,!FLOOKUP_UPDATE;exact Ts.
- intros p q P0 Q0;unfold heap_ptr_at in P0,Q0;rewrite Ptr in P0;rewrite Stop in Q0;injection P0 as <-;injection Q0 as <-;exact(proj1 Span). }
refine(iterator_chain s z t tx stop Stop Prefix _).
destruct(setter_layout_globals z last stop rv MapZ Stop Align (proj2 Span) Eval)as(_ & hi & H & _).
refine(iterator_chain z last t tx hi H _ (iterator_data last t tx (f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End))).
exact(iterator_peer_set z last bs pl rows n bo arr tx log builder msg fence first account_row tab key value rv
(proj1 Layout) ltac:(right;left;reflexivity) ltac:(discriminate) Slot MapZ Tab Key Value Eval).
Qed.
End Qcpd.

Module QcEN.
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
Import QV5 Qcpd QbYj Qanv Qdc QtX Qbpm Qzs QaHo QcEL.
Import Qbp QaTJ Qbsa Qas3 QY QT Qa1S QU QaE QQ Qa7 Qab QOF QJ QhW Qac Qag QdK Qay4 QaRI QaH QBQ QN Qar Qaz Qbv QaJ Qad Qgy QyN QaR Qw7.
Import QajI QxX Qa5S QSh QaxB.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy QWj.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Import QtX Qbpm QcEL.


Theorem count_iterator_commit (en t:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
forall ca,has_word en(strlit "addr")ca ->count_address en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
iterator_directory_step en t tx.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap ca Addr Res Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
count_address st bs tx msg fence first ca /\iterator_directory_step en st tx).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Live & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (conj _ _))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)).
- destruct Live as[L|Q];[now left|right].
refine(reserved_address_key_keep u v _ _ _ _ _ _ _ Q).
intros X RX;exact(proj1(history_relocation_data log u v bs tx msg fence first Data Dom Byte X RX)).
- destruct Tables as(hp & _ & _ & _ & H & _).
exact(iterator_chain en u v tx hp H Cov(iterator_data u v tx Data Dom Byte)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Live & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof Tables as(hp & _ & _ & _ & Ptr & _).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
assert(Dir:iterator_directory_step en v tx).
{ exact(iterator_chain en u v tx hp Ptr Cov
(count_iterator_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Eval)). }
destruct Live as[Sep|AtKey].
+ assert(Keys:count_set_keys en tx).
{ intros u0 z hp0 row key Visit0 Arg _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en u0 ca (proj1 Map) Addr Visit0)as Exact.
change(FLOOKUP(locals u0)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold has_word in Arg;rewrite Exact in Arg;now injection Arg).
destruct Order as(Lo & Hi);subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z h row key=>Keys u z h row key Visit)Eval)
as(A & B & L & N & _).
exact(conj A(conj B(conj L(conj N(conj(or_introl Sep)Dir))))).
+ destruct(reserved_address_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval)
as(A & B & L & N & Keep & _).
exact(conj A(conj B(conj L(conj N(conj(or_intror(reserved_address_key_keep u v _ _ _ _ _ _ Keep AtKey))Dir))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj _ _))))).
+ destruct Live as[L|Q];[now left|right].
refine(reserved_address_key_keep u v _ _ _ _ _ _ _ Q).
intros X RX;exact(proj1(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X RX)).
+ exact(iterator_chain en u v tx hp Ptr Cov
(count_iterator_destroy u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(conj Res(iterator_data en en tx eq_refl eq_refl eq_refl)))))))
as(_ & _ & _ & _ & _ & Cov);exact Cov.
Qed.
End QcEN.

Module Qaiy.
Import Qae QY Qad Qanv QcEM QcEN QV5 QbYj QqW Qcpd.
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
Import Qk6 Qy9 Qaw QpU Qa69 Qa7h Qdc Qas QT QU QaFH Qap Qak QLt QLD Qja Qsf QQ QcZ Qa7 Qab Qai QJ QhW Qg6 Qac Qamb QbIm Qaa QaH QaQ QN QG Qaz Qao QsX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qbp QaTJ Qbsa Qas3 QY QT Qa1S QU QaE QQ Qa7 Qab QOF QJ QhW Qac Qag QdK Qay4 QaRI QaH QBQ QN Qar Qaz Qbv QaJ Qad Qgy QyN QaR Qw7.
Import QajI QxX Qa5S QSh QaxB.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy QWj.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Import QanV Qced Qhr Qhu Qam QaY.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(function_body guestFn_get_account).

Import QcZU Qzs QtX QbMn QaHo Qrf.



Definition count_live {F} tx outer src(s:state 64 F):=
exists hp,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\w2n tx+72<=w2n hp /\
storage_iterator_directory s tx hp outer src.

Lemma count_live_data {F}(s t:state 64 F)tx outer src:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
count_live tx outer src s ->count_live tx outer src t.
Proof.
intros D M B(hp & H & Hi & Fit & Dir).
assert(T:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(f_equal snd D:globals t=globals s);exact H).
exists hp;exact(conj T(conj Hi(conj Fit(iterator_data s t tx D M B hp hp outer src H T Dir)))).
Qed.

Lemma count_live_frame {F}(s t:state 64 F)tx outer src:state_frame t=state_frame s ->
count_live tx outer src s ->count_live tx outer src t.
Proof.
intro E;exact(count_live_data s t tx outer src(f_equal (@memory_globals F) E)
(f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E)).
Qed.
Theorem count_helper_live input ctxt s0 k lower (s t:S) body ret bs pl rows n bo arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
mapped s ->(body=lookup ->reached QG.entry_call start lookup s) ->
List.In body [clear_storage;lookup;commit] ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->count_helper s body bs pl rows n bo arr ->
forall tx outer src,count_live tx outer src s ->count_live tx outer src t.
Proof.
intros D start U P Ms Origin Kind Run Time Work tx0 outer src (hp & H & Hi & Fit & Dir).
destruct(count_helper_exit input ctxt s0 k lower s t body ret bs pl rows n bo arr
D U P Ms Origin Kind Run Time Work)as(tx1 & j & b & m & f & a & Tables & _ & _ & Step).
destruct(Step (message_table_regions bs pl rows n bo arr tx1 j (BuilderKeyBuffer b) f a) Tables)
as((top & os & fs & ws & T & _ & Max & _ & Bound & Fence & Msg & First & _) & _).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Name & _).
pose proof(proj1 Dir)as Ts;rewrite Ts in Name;injection Name as <-.
exists top;split;[exact T|split;[exact Max|split;[lia|]]].
destruct Work as(tx & log & buf & msg & fence & first & (RM & Reads & Fields & Links) & Order & Key & Front &
Before & After & LogBo & KeyBo & Log & Cap & Supported & Query).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Nm & _).
rewrite Ts in Nm;injection Nm as <-.
set(builder:=BuilderKeyBuffer buf).
enough(Advance:iterator_directory_step s t tx0)by exact(Advance hp top outer src H T Dir).
destruct Kind as[<-|[<-|[<-|[]]]].
- exact(count_iterator_destroy s t bs pl rows n bo arr tx0 log builder msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Run).
- destruct(Query eq_refl)as(addr & Addr & Lookup).
refine(count_iterator_getter input ctxt s0 k s t ret lower bs pl rows n bo arr tx0 log builder msg fence first
D (Origin eq_refl) U P Run Time Front addr _ Addr (conj RM Reads)).
destruct Lookup as[L|R];[now left|right;exact(reserved_address_key_reads s bs tx0 msg fence first addr R Reads)].
- destruct(Supported eq_refl)as(addr & Addr & OK).
exact(count_iterator_commit s t bs pl rows n bo arr tx0 log builder msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap addr Addr OK Run).
Qed.
End Qaiy.

Module Qb5J.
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
Import QaA QT Q0v QU QaAJ QaLS QZ QaI QaG QQ Qab Qaf QJ Qac Qeu Qbx QN QcD Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).

Import Qar Qbfg Qaiy QV5 Qht QbK QqW QY Qam QaDU Qsu.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Lemma count_live_older {F}(s t:state 64 F)tx outer src hp top:
count_live tx outer src s ->heap_ptr_at s hp ->heap_ptr_at t top ->
w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
count_live tx outer src t.
Proof.
intros(h & P & Hi & Fit & Dir)H T (Le & Cap) G D B W.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
pose proof Dir as(Ts & (_ & Field) & Row & _).
exists top;split;[exact T|split;[exact Cap|split;[lia|]]].
refine(count_iterator_directory_frame s t tx (conj D(conj B _)) (eq_trans G Ts) _ hp top outer src H T Dir).
- split.
+ unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros h1 r Ready F0 b len a Part C;rewrite Field in F0;injection F0 as E.
pose proof(reusable_address_unique s hp h1 outer r (proj1 Row) Ready E)as Id;subst r.
pose proof(row_segments_below s hp outer b len Row Part).
apply W;unfold contained_word in C;lia.
- intros p q A Z;unfold heap_ptr_at in A,Z,T;rewrite H in A;rewrite T in Z;injection A as <-;injection Z as <-;exact Le.
Qed.

Section Live.
Context {F}(root:prog 64)(start:state 64 F)(tx:word 64)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(count_live tx outer src).
Hypothesis M:mapped start.
Hypothesis Lookup:returning_account_leaf root start lookup_body L L.
Hypothesis Commit:returning_account_leaf root start commit_body L L.

Lemma commit_balance_live mid post rv:
reached root start commit_balance mid ->L mid ->
evaluate(commit_balance,mid)=(Some(panSem.Return rv),post) ->L post.
Proof.
intros At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0))) mid post rv eq_refl After)as(u & Invoke & Ret).
destruct(returning_local_call mid u None(strlit "modify_state_commit")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start (Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn2:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body mid _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ At) Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun (count_live_frame mid (set_locals ps(dec_clock mid)) _ _ _ eq_refl Ready))as Kept.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval]in Ret;injection Ret as _ <-.
exact(count_live_frame last (empty_locals u) _ _ _ Frame Kept).
Qed.

Theorem count_credit_live:returning_account_leaf root start credit_body L L.
Proof.
intros s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & Lk & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
pose proof(Lookup _ _ _ Enter Look (count_live_frame s (set_locals ls(dec_clock s)) _ _ _ eq_refl Input))as Live.
pose proof Live as(hp & H & Hi & _).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(account_update_before_commit _ start b fin hp rv M Next H Hi Rest)as(mid & post & At & After & Finish & _ & (G & W) & Range & Dom & Byte).
assert(Ready:L mid).
{ refine(count_live_older b mid tx outer src hp (heap_next hp(n2w 56)) (count_live_frame z b _ _ _ eq_refl Live) H _ ltac:(lia) _ Dom Byte W).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity. }
exact(count_live_frame fin t _ _ _ End (count_live_frame post fin _ _ _ Finish(commit_balance_live mid post rv At Ready After))).
Qed.
End Live.
End Qb5J.

Module QcZV.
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
Import QaA QT Q0v QU QaAJ QaLS QZ QaI QaG QQ Qab Qaf QJ Qac Qeu Qbx QN QcD Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).

Import Qar Qbfg Qaiy QV5 Qht QbK QqW QY Qam QaDU Qsu.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import Qb5J.

Lemma account_field_older {F}(s t:state 64 F)hp off value:
mapped s ->has_word s(strlit "a")hp ->w2n hp+off<dimword 64 ->
evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->
globals t=globals s /\has_word t(strlit "a")hp /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M A Room E;destruct(store_keeps_bindings _ _ _ _ E)as(L & G).
split;[exact G|split;[unfold has_word;rewrite L;exact A|]].
intros x Cell;refine(store_above s t _ _ _ (w2n hp) M (increment_eval _ _ _ _ A) _ E x ltac:(lia)).
rewrite frame_slot_offset by exact Room;lia.
Qed.
Section Live.
Context {F}(root:prog 64)(start:state 64 F)(tx:word 64)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(count_live tx outer src).
Hypothesis M:mapped start.
Hypothesis Lookup:returning_account_leaf root start lookup_body L L.
Hypothesis Commit:returning_account_leaf root start commit_body L L.

Hypothesis Destroy:returning_account_leaf root start (function_body guestFn_destroy_storage) L L.
Theorem count_clear_live:returning_account_leaf root start clear_body L L.
Proof.
intros s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "destroy_storage")args) clear_after_destroy s t rv eq_refl Run)as(u & Invoke & Tail).
destruct(returning_local_call s u None(strlit "destroy_storage")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start (Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn D)as ->.
pose proof(Destroy _ _ _ Child CallRun(count_live_frame s (set_locals ps(dec_clock s)) _ _ _ eq_refl Live))as La.
pose proof(count_live_frame last u _ _ _ Frame La)as Lu.
assert(AtU:reached root start clear_after_destroy u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs & pc & ls & rt & ret & z & fin & A & Lk & Enter & Look & Next & Rest & End & _).
assert(Fn2:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ AtU) Fn2 Lk)as ->.
pose proof(Lookup _ _ _ Enter Look(count_live_frame u (set_locals ls(dec_clock u)) _ _ _ eq_refl Lu))as Lz.
pose proof Lz as(hp & H & Hi & _).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence account_copy_call clear_first_store b fin rv eq_refl Rest)as(c & Copy & Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(fresh_account_copy_call b c hp Mb H Hi Copy)as(Ac & Range & (G & W)).
assert(AtC:reached root start clear_first_store c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(returning_sequence (Store(increment(strlit "a")(n2w 0))(Const(n2w 0))) clear_last_store c fin rv eq_refl Writes)as(d & Zero & More).
pose proof(w2n_lt(heap_next hp(n2w 56)))as Limit.
destruct(account_field_older c d hp 0 _ (path_mapped _ _ _ _ M AtC) Ac ltac:(lia) Zero)as(Gd & Ad & Wd).
assert(AtD:reached root start clear_last_store d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(returning_sequence (Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash"))) commit_balance d fin rv eq_refl More)as(mid & Hash & After).
destruct(account_field_older d mid hp 48 _ (path_mapped _ _ _ _ M AtD) Ad ltac:(lia) Hash)as(Gm & _ & Wm).
assert(At:reached root start commit_balance mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
destruct(evaluate_invariants _ _ _ _ Copy)as(Dc & _ & Bc & _).
destruct(evaluate_invariants _ _ _ _ Zero)as(Dd & _ & Bd & _).
destruct(evaluate_invariants _ _ _ _ Hash)as(Dm & _ & Bm & _).
assert(Ready:L mid).
{ refine(count_live_older b mid tx outer src hp (heap_next hp(n2w 56))
(count_live_frame z b _ _ _ eq_refl Lz) H _ ltac:(lia) _ (eq_trans Dm(eq_trans Dd Dc)) (eq_trans Bm(eq_trans Bd Bc)) _).
- unfold heap_ptr_at;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity.
- rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity.
- intros x B;exact(eq_trans(Wm x B)(eq_trans(Wd x B)(W x B))). }
exact(count_live_frame fin t _ _ _ End
(commit_balance_live root start tx outer src M Commit mid fin rv At Ready After)).
Qed.
End Live.
End QcZV.

Module Qamf.
Import Qan.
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
Import QaA QT Q0v QaAJ QaG QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import QaLS QWk QeF Qrj QasH QmF Qdi Qb2 QbZ QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qanq QbX8 Qbvg Qi4 Qbt QbC Quk.

Import Qbfg QYb Qana QaY Qxw Qap QaQ Qaw QaH Qas Qby Qaz QaE Qam QZ.
Import Parameters.


Import Qaiy QcZV Qb5J QW3 QV5 QdK QeT Qat Qbp Qag Qgt QqW.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).

Definition listed_leaf (leaf:prog 64->bool) root (p:prog 64):=
leaf p && bool_decide(List.In p(invariant_sites leaf root)).
Lemma listed_control leaf root allow p:
checked_frame_control leaf allow p=true ->
(forall q,List.In q(invariant_sites leaf p) ->List.In q(invariant_sites leaf root)) ->
checked_frame_control (listed_leaf leaf root) allow p=true.
Proof.
induction p;cbn[checked_frame_control invariant_sites];intros Check Sub;
lazymatch type of Check with context[if leaf ?q then _ else _] =>
unfold listed_leaf at 1;destruct(leaf q)eqn:L;
[assert(H:bool_decide(List.In q(invariant_sites leaf root))=true)
by(apply bool_decide_spec;apply Sub;left;reflexivity);rewrite H;reflexivity|]
end;cbn[andb];try exact Check;try discriminate Check.
all:try solve[apply IHp;assumption].
all:apply Bool.andb_true_iff in Check as[A B];apply Bool.andb_true_iff;split.
all:try assumption.
all:try solve[apply IHp;[assumption|intros;apply Sub;right;assumption]].
all:first[apply IHp1;[exact A|intros;apply Sub;apply in_or_app;left;assumption]
|apply IHp2;[exact B|intros;apply Sub;apply in_or_app;right;assumption]].
Qed.
Definition directory_leaf:=listed_leaf receipt_leaf receipt_prefix.
Local Example receipt_normal_checked:
checked_frame_control directory_leaf receipt_callee receipt_prefix=true.
Proof. apply listed_control;[vm_compute;reflexivity|auto]. Qed.

Lemma receipt_division_normal (s t:S)ret:
code s=guest_table ->
evaluate(function_body guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s.
Proof.
intros C E;pose proof E as Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & L & _).
cbn [extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals s)(strlit "x"))as[x|]eqn:X;[|discriminate].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udiv,One)))by(vm_compute;reflexivity).
rewrite C in L.
unfold lookup_code in L.
rewrite Fn in L.
destruct(_ && _)%bool eqn:A in L;[clear L|discriminate L].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|a b xs ys Eq Tail];subst a b xs ys.
destruct x as[[w]|fs|name fs];[exact(division_data s t w ret C X Run)|discriminate Eq|discriminate Eq].
Qed.

Definition directory_leafs (caller:S) tx outer src :=
forall body,List.In body [function_body guestFn_destroy_storage;lookup_body;commit_body] ->
returning_account_leaf receipt_prefix caller body (count_live tx outer src)(count_live tx outer src).

Definition directory_writes (caller:S) tx outer src:=
let L:=count_live tx outer src in
(forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->normal_frame receipt_prefix caller L p) /\
returning_frame_calls receipt_prefix caller L
(fun f=>existsb(fun k=>bool_decide(f=k))(map strlit ["lst_new";"encode_receipt";"lst_push"])).

Theorem count_directory_walk (caller cut:S) tx outer src:
mapped caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
directory_leafs caller tx outer src ->directory_writes caller tx outer src ->
count_live tx outer src caller ->count_live tx outer src cut.
Proof.
intros M Run Steps (Stores & Others) Init.
set(P:=count_live tx outer src (F:=HostMemory.HostMemory)).
assert(Calls:returning_frame_calls receipt_prefix caller P receipt_callee).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu.
pose proof(count_live_frame (state_frame u) u _ _ _ eq_refl Inv)as I.
apply(count_live_frame v(state_frame v)_ _ _ eq_refl).
unfold receipt_callee in Check;repeat rewrite Bool.orb_true_iff in Check;destruct Check as[R|[D|W]].
- destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
exact(count_live_data u v _ _ _ (receipt_read_env f R vs body ls rt Lookup u v _ Cu Eval)Dom Byte I).
- unfold receipt_division in D;apply bool_decide_spec in D;subst f.
assert(Fn:FLOOKUP guest_table(strlit "udiv_small5")=Some([(strlit "x",One)],(function_body guestFn_udiv_small5,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
exact(count_live_data u v _ _ _ (receipt_division_normal u v value Cu Eval)Dom Byte I).
- destruct(decide(f=strlit "create_ether"))as[->|N].
+ assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(count_credit_live _ _ tx outer src M (Steps _ (or_intror(or_introl eq_refl)))
(Steps _ (or_intror(or_intror(or_introl eq_refl)))) u v value Visit Eval I).
+ destruct(decide(f=strlit "clear_account_preserving_balance"))as[->|K].
* assert(Fn:FLOOKUP guest_table(strlit "clear_account_preserving_balance")=Some([(strlit "addr",One)],(clear_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(count_clear_live _ _ tx outer src M (Steps _ (or_intror(or_introl eq_refl)))
(Steps _ (or_intror(or_intror(or_introl eq_refl))))(Steps _ (or_introl eq_refl)) u v value Visit Eval I).
* apply(count_live_frame (state_frame v)v _ _ _ eq_refl).
refine(Others f vs body ls rt _ Lookup u v value Visit Eval Inv).
unfold receipt_mutator,receipt_writers in W.
apply existsb_exists in W as(k & Mem & Eq);apply bool_decide_spec in Eq;subst k.
apply existsb_exists;exists f;split;[cbn[List.map List.In]in *;intuition congruence|apply bool_decide_spec;reflexivity]. }
assert(Leaf:forall p,directory_leaf p=true ->normal_frame receipt_prefix caller P p).
{ intros p Q;unfold directory_leaf,listed_leaf in Q;apply Bool.andb_true_iff in Q as(Q & Found).
apply bool_decide_spec in Found;unfold receipt_leaf in Q;destruct(receipt_store p)eqn:St in Q;[exact(Stores p Found St)|].
intros x y r Visit E _ I;change(arithmetic_read_only receipt_reader p=true)in Q.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(count_live_data (state_frame x)(state_frame y) _ _ _
(arithmetic_read_only_sound _ receipt_read_env p Q x y r(path_code _ _ (proj1 M)_ _ Visit) E)D B I). }
apply(count_live_frame (state_frame cut)cut _ _ _ eq_refl).
exact(checked_normal_frame_control receipt_prefix caller P(proj1 M)directory_leaf receipt_callee Calls Leaf
receipt_prefix receipt_normal_checked caller cut None(reached_root _ _) Run Logic.I
(count_live_frame caller (state_frame caller)_ _ _ eq_refl Init)).
Qed.
End Qamf.

Module Qaz9.
Import Qan.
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
Import QaA QT Q0v QaAJ QaG QQ Qab Qaf QJ Qac Qeu Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import QaLS QWk QeF Qrj QasH QmF Qdi Qb2 QbZ QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qanq QbX8 Qbvg Qi4 Qbt QbC Quk.

Import Qbfg QYb Qana QaY Qxw Qap QaQ Qaw QaH Qas Qby Qaz QaE Qam QZ.
Import Parameters.


Import Qaiy QcZV Qb5J QW3 QV5 QdK QeT Qat Qbp Qag Qgt QqW.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).


Import QgV QaDi Qamf QbG Qox Qar QbK Qht QY QaAL Qsu Qah Qqg Qap Qcg Qcx Qgh Qay QbR QwP QNW QbU Qqq Qoq.

Definition directory_word (tx:word 64) outer (a:word 64):=
a=(tx+n2w 32)%w \/exists b len,instance_segments outer b len /\contained_word b len a.

Lemma directory_word_range (s:S)tx outer src hp:
heap_ptr_at s hp ->count_live tx outer src s ->
w2n sponge_frontier<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
forall a,directory_word tx outer a ->w2n tx<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros H (h & P & _ & Fit & _ & _ & Row & _) Low First a [->|(b & len & Seg & C)].
- unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
pose proof(row_segments_below s hp outer b len Row Seg).
pose proof(earlier_region_apart s hp outer (n2w 0) (w2n tx) Row ltac:(change(w2n(n2w 0:word 64))with 0;lia)
(n2w 0) (w2n tx) b len (conj eq_refl eq_refl) Seg)as Apart.
unfold contained_word in C;unfold segment_apart in Apart;change(w2n(n2w 0:word 64))with 0 in Apart;lia.
Qed.

Lemma directory_word_step (s t:S)tx outer src hp top:
count_live tx outer src s ->heap_ptr_at s hp ->heap_ptr_at t top ->
w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,directory_word tx outer a ->memory t a=memory s a) ->
count_live tx outer src t.
Proof.
intros(h & P & _ & Fit & Dir)H T (Le & Cap) G D B W.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
pose proof Dir as(Ts & (_ & Field) & Row & _).
exists top;split;[exact T|split;[exact Cap|split;[lia|]]].
refine(count_iterator_directory_frame s t tx (conj D(conj B _)) (eq_trans G Ts) _ hp top outer src H T Dir).
- split;[apply W;left;reflexivity|].
intros h1 r Ready F0 b len a Part C;rewrite Field in F0;injection F0 as E.
pose proof(reusable_address_unique s hp h1 outer r (proj1 Row) Ready E)as Id;subst r.
apply W;right;exists b,len;auto.
- intros p q A Z;unfold heap_ptr_at in A,Z,T;rewrite H in A;rewrite T in Z;injection A as <-;injection Z as <-;exact Le.
Qed.

Definition directory_store_clear (caller:S) tx outer:=
forall a e s,List.In (panLang.Store a e)(invariant_sites receipt_leaf receipt_prefix) ->
reached receipt_prefix caller (panLang.Store a e)s ->
forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->
forall c,directory_word tx outer c ->misses_words c dst(flatten v).

Lemma directory_stores (caller:S) tx outer src:
directory_store_clear caller tx outer ->
forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->normal_frame receipt_prefix caller (count_live tx outer src) p.
Proof.
intros Clear p Site Store s t r At E N I.
destruct p;try discriminate Store.
pose proof(count_live_frame (state_frame s) s _ _ _ eq_refl I)as Live.
pose proof Live as(h & H & Hi & _).
assert(Word:forall c,directory_word tx outer c ->memory t c=memory s c /\globals t=globals s).
{ intros c C;refine(Qox.store_keeps s t _ _ _ c E _);intros dst v A V;exact(Clear _ _ s Site At dst v A V c C). }
pose proof(proj2(Word _ (or_introl eq_refl)))as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(count_live_frame t(state_frame t)_ _ _ eq_refl).
refine(directory_word_step s t tx outer src h h Live H _ ltac:(lia) _ D B (fun c C=>proj1(Word c C))).
- unfold heap_ptr_at;now rewrite G.
- now rewrite G.
Qed.

Local Example directory_allocators:forallb(fun p=>check_marks [] p && writes_other_heap p && excludes_site mem_init_mark after_memory_init p &&
keeps_key(strlit "ts")preserves_transaction_pointer p)
[function_body guestFn_lst_new;function_body guestFn_encode_receipt;function_body guestFn_lst_push]=true.
Proof. vm_compute;reflexivity. Qed.

Definition directory_push_header (caller:S)(tx:word 64):=
forall s,reached receipt_prefix caller (function_body guestFn_lst_push)s ->
exists l data n cap,
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) /\
FLOOKUP(locals s)(strlit "esz")=Some(ValWord(n2w 8)) /\
gas_cell s l 0=panSem.Word data /\gas_cell s l 8=panSem.Word n /\gas_cell s l 16=panSem.Word cap /\
w2n l+24<=w2n tx /\w2n n<=w2n cap /\w2n cap<=w2n heap_limit.

Theorem directory_writes_from_ranges (caller:S) tx outer src:
mapped caller ->keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier ->
w2n sponge_frontier<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
directory_store_clear caller tx outer ->directory_push_header caller tx ->
directory_writes caller tx outer src.
Proof.
intros M Scratch Low First Stores Header;split;[exact(directory_stores caller tx outer src Stores)|].
intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
pose proof(count_live_frame (state_frame u) u _ _ _ eq_refl Inv)as I.
pose proof I as(hp & H & Hi & _).
assert(Kind:List.In body[function_body guestFn_lst_new;function_body guestFn_encode_receipt;function_body guestFn_lst_push]).
{ apply existsb_exists in Check as(k & Mem & Eq);apply bool_decide_spec in Eq;subst k.
cbn[List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup];left;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup];right;left;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup];right;right;left;reflexivity. }
pose proof directory_allocators as Safe;apply forallb_forall with(x:=body)in Safe;[|exact Kind].
repeat rewrite Bool.andb_true_iff in Safe;destruct Safe as(((Marks & Pure) & No) & Pres).
destruct(returning_marked_heap_floor body u v (w2n hp)value (proj1 Mu) Marks Pure No
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Eval)as(top & Pt & Le & Limit).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
apply(count_live_frame v(state_frame v)_ _ _ eq_refl).
refine(directory_word_step u v tx outer src hp top I H Pt (conj Le Limit)
(run_keeps_key _ _ (proj1 message_transaction_pointer) (body,u)(proj1 Mu)Pres _ _ Eval) D B _).
intros a W;destruct(directory_word_range u tx outer src hp H I Low First a W)as(Lo & End).
destruct Kind as[<-|[<-|[<-|[]]]].
- exact(fresh_list_keeps_cell u v hp _ a Mu H Hi End Eval).
- exact(encoded_receipt_frame u v hp _ _ _ _ Mu H Hi (encoder_entry_layout caller M u Visit Scratch) Eval a ltac:(lia) End).
- destruct(Header u Visit)as(l & data & n & cap & L & Size & A & N & C & Bound & Count & Fit).
refine(lst_push_keep u v l (n2w 8)data n cap hp a value (proj1 Mu)L Size A N C _ Count _ H Hi End ltac:(right;lia) Eval).
+ pose proof(w2n_lt tx);lia.
+ change(w2n heap_limit)with 2952790016 in Fit;change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qaz9.

Module QPo.
Import Qame.
Import Q36.
Import Qaz9 Qgy QaR QaJ QqW QbU Qap.
Import Qaiy Qamf Qi4.
Import Qbs Qa5.
Import QV5.
Import Qaon QJM QbZ Qho QaP.
Import Qan8 Q3z QEK.
Import Qamq.
Import QadA QVt.
Import Qj7.
Import Qans Qmn Qlq Qbg Qao Qab.
Import QGZ QL5.
Import Qrz QBR QZ Qfm QKy.
Import Q7o Qh6 Qag.
Import QQ QQ2 QQR QOQ QaY Qn9 Qik.
Import Qsh QabZ Qant QPe Qrc QgL QoO.
Import QRi Qalu.
Import QHU QGz Qis Qh5 QuA.
Import Qxr.
Import QuE.
Import QwH.
Import Qq9.
Import QY Qam.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qaw QcA Ql9 QbF Qby Qd4 Qas QuH Qid QT QU QnG Qbl Qn8 Qap QBT Qgo Qep Qrt QvJ Qtn Qdh Qa7 Qkz Qcb Qai Ql2 QJ Qde Qac Qo1 QkB QpN QJt QIg Qua Qzh QJr QqC QFV Qus Qt4 QvN QAi QnJ QEZ Qhy QN Qar QG Qaz Qp0 Qsb Qtx Qtf QqW Qpp Qsu QoC QbY QbA Qyl Qad Qgy QdJ QyJ.
Import QJK QFK QGe QaV Qay QBV Qa0 Qab8.
Import extra.
Import QRp.
Import Qq6.
Import QlW Qre Qio Qdf QlH QHw Qwh QvD.
Import QQe QO3 Qvh QHE QbE.
Import QK7 QPu.
Import QRf QRg QaX QbW.
Import QGy.
Import QOW QQQ.
Import Qiq Qah Qaf QPF Qaa.
Import Qw4.
Import Qcw QbK QiB.
Import QJc QpC QOM QP2 Qds Qn6 QdI Qdu Qdn.
Import QjX QaQ.
Import QzZ Qbj QrE Qd7 QfF QiP QCl.
Import QDU QPV QQG QPk.
Import QPG QNk QRO QON.
Import QLx Qiz.
Import QLT QMW QOV.
Import QMq QCP QQP QQ7.
Import QFY Qa3 Qbe QaJ QaH.
Import QQ8 QQ9 QPP QRy QQq QR7 QQK QSB QSL QQL QTp.
Import QSk Qbi QUi.
Import QY1 QcJ.
Open Scope N_scope.
 
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUJ QRz Qs0 Qmd Qh6 QpN.
Import QH3 Qak8 Qml Qah Qbc QbN Qaf Qaa QaQ.

Import QNy QLz QZf Q2P Qhu Qh5 QGZ QoO Qrc QXx.

 
Theorem count_archive_words (sys caller u:S) bs arr buf v prev Inner hp0 registry oldRegions private
tx msg fence first owns:
scan_archive sys bs arr buf v prev Inner hp0 registry oldRegions private ->
heap_ptr_at sys tx ->w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
high_target_words sys sys caller bs tx arr ->
owns_kept private caller u ->owns_kept (scan_archive_segments Inner) caller u ->
runtime_tables_owning u bs tx msg fence first (prior_reservation sys bs tx arr owns) ->
owns_kept private sys u /\owns_kept (scan_archive_segments Inner) sys u /\
forall c l,scan_archive_segments Inner c l ->
runtime_tables_owning u bs tx msg fence first(fun p k=>owns p k \/(p=c /\k=l)).
Proof.
intros (_ & _ & (last & dir & origin & packet & records & zones & X & Saved & -> & Clear) &
_ & _ & Installed & _) Ptr Floor Key Kept PV QV Group.
assert(Limit:forall h,heap_ptr_at sys h ->w2n h<=w2n tx).
{ intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;lia. }
split.
- pose proof(clear_scan_kept sys sys caller bs tx arr _ Floor Key (Clear tx Ptr) Kept)as Old.
intros b len a Part W;exact(eq_trans(PV b len a Part W)(Old b len a (or_introl Part) W)).
- split.
+ intros c l a (q & I & Seg) W.
destruct(Installed q I)as((Bounds & _) & T).
exact(eq_trans(QV c l a (ex_intro _ q (conj I Seg)) W)(Kept q (T tx Limit) c l Seg (proj1(Bounds c l Seg)) a W)).
+ intros c l (q & I & Seg).
refine(runtime_table_restriction u bs tx msg fence first _ _ _ Group).
intros b len [B|(-> & ->)];[now left|right].
exists q;exact(conj(proj2(Installed q I)tx Limit) Seg).
Qed.

Import Qhr Qgo QhW.
Import Qae5 Qac.
Import QJD.
Definition payment_scan (start sys caller b:S) bs pl rows n bo arr :=
forall buf v prev (Inner:table_instance->Prop) hp0 registry oldRegions private,
selected_archive sys bo bs arr buf v prev Inner hp0 registry oldRegions private ->
exists tx log cell dir floor packet stop msg fence first initialX,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
w2n arr+128<=floor /\
message_warm_order b msg /\
payment_packet start caller bs pl rows n bo arr tx log buf msg fence first /\
owns_kept (required_scan_read sys dir) sys b /\
96<=w2n stop-w2n packet /\
history_iterator_at (w2n packet+96) caller caller bs pl rows n bo arr tx log buf msg fence first /\
high_target_words sys sys caller bs tx arr /\
owns_kept private caller b /\owns_kept (scan_archive_segments Inner) caller b /\
count_motion sys caller packet /\
(forall p,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord p) ->unchanged_index_header sys b p) /\
named_storage_index_covered b initialX /\
account_scan_workspace b bs tx buf arr msg owns initialX /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations (avoids_scan private) initialX hp0 hp packet /\
private_storage_apart registry oldRegions records zones /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) /\
w2n msg+176<=w2n packet /\
runtime_tables_owning b bs tx msg fence first (prior_reservation sys bs tx arr owns) /\
account_snapshot sys b bs tx /\
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).



Theorem payment_scan_inputs (start sys caller u:S) bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start tx_body sys ->
count_state start sys bo arr pl rows n bs cell ->
reached tx_body sys system_incorporate_call u ->
w2n bs+80<=w2n bo ->w2n(block_key_address bs)+52<=w2n bo ->
reached message_continuation caller system_incorporate_call u ->
w2n sponge_frontier<=w2n bs ->
keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier ->
mapped caller ->forall cut,evaluate(receipt_prefix,caller)=(None,cut) ->
state_frame cut=state_frame u ->
(forall tx outer src,directory_leafs caller tx outer src) ->
(forall tx log buf msg fence first (packet:word 64),
payment_packet start caller bs pl rows n bo arr tx log buf msg fence first ->
w2n msg+176<=w2n packet ->
directory_push_header caller tx /\
(forall hp outer src,heap_ptr_at caller hp ->storage_iterator_directory caller tx hp outer src ->
directory_store_clear caller tx outer) /\
transaction_fields_after_record caller tx /\
receipt_cache_owner u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
indexed_transfer_tables u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
(forall w q,live_cache u w q ->live_cache caller w q) /\
iterator_reservation (w2n packet+96) caller u bs pl rows n bo arr tx log buf msg fence first) ->
selected_scan sys bo bs arr ->payment_scan start sys caller u bs pl rows n bo arr ->
count_scan_work sys u u bs pl rows n bo arr /\linked_block_index u bs.
Proof.
intros M Base Root State Route Low Key Reach Front Scratch MC cut Run Frame Leaves Packets Sel Work.
pose proof(Qbs.reached_domain _ _ _ _ Reach)as Dom.
pose proof(Qbg.reached_byte_order _ _ _ _ Reach)as Byte.
split.
- intros buf v prev Inner hp0 registry oldRegions private Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)
as(tx & log & name & dir & floor & packet & stop & msg & fence & first & initialX &
ArrFloor & Warm & Data & DirKeep & Size & Iter & Kept & PV & QV &
OldMotion & Header & Index & Workspace & Input & FitPacket &
Protected & Snap & WSName & LogName).
destruct(Packets tx log buf msg fence first packet Data FitPacket)as(Push & Clear & Ordered & Owner & (RM & Reads & Name & Fields) & Live & Move).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(count_record_base start sys u tx M Base Root Route Ts)as Ptr.
pose proof State as((((_ & (idx & hh & key & j & b & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _) & _) & _) & _).
destruct(count_archive_words sys caller u bs arr buf v prev Inner hp0 registry oldRegions private tx msg fence first _
(proj1 Archive) Ptr ltac:(lia) ltac:(lia) Kept PV QV Protected)as(Private & Keep & Watch).
assert(SourcePub:history_source_publication u u bs pl rows n bo arr tx log buf msg fence first packet stop).
{ split;[exact(proj1 Input)|split;[reflexivity|split;[reflexivity|split;intros;reflexivity]]]. }
assert(Dirs:iterator_directory_step caller u tx).
{ intros hp top outer src H T Dir.
pose proof Iter as(_ & _ & _ & h & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(P & _ & Max & BsLow & Tx & Fence & Msg & First & _) & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(Initial:count_live tx outer src caller)by(exists hp;exact(conj H(conj Max(conj (ltac:(lia):w2n tx+72<=w2n hp) Dir)))).
assert(Outer:w2n tx+72<=w2n(table_address outer)).
{ exact(Ordered (Build_record_table 32 20 24 8) _ ltac:(right;right;right;left;reflexivity) (proj2(proj1(proj2 Dir)))). }
pose proof(directory_writes_from_ranges caller tx outer src MC Scratch ltac:(lia) Outer (Clear hp outer src H Dir) Push)as Writes.
destruct(count_live_frame cut u tx outer src (eq_sym Frame)
(count_directory_walk caller cut tx outer src MC Run (Leaves tx outer src)Writes Initial))
as(last & End & _ & _ & Final).
unfold heap_ptr_at in End,T;rewrite T in End;injection End as <-;exact Final. }
assert(Grow:forall h top,heap_ptr_at caller h ->heap_ptr_at u top ->w2n h<=w2n top).
{ intros h top H T.
destruct Iter as(_ & _ & _ & oldhp & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(P & _ & Limit & _) & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exact(count_receipt_heap caller cut u (proj1 MC) Run Frame h top H Limit T). }
pose proof(count_iterator_update caller u (w2n packet+96) bs pl rows n bo arr tx log buf msg fence first Iter Dirs Dom Byte Grow Live Move)as Iterator.
assert(Motion:count_motion sys u packet).
{ destruct OldMotion as(bound & Size0 & Steps);exists bound;split;[exact Size0|].
intros w q A w' q' B;exact(Steps w q A w' q' (Live w' q' B)). }
exists tx,log,name,dir,floor,packet,stop,msg,fence,first,u,initialX.
cbn zeta;do 19(split;[assumption|]);exact LogName.
- destruct(selected_scan_origin start sys bo arr pl rows n bs cell M Base Root Sel State)
as(buf & v & prev & Inner & hp0 & registry & oldRegions & private & Archive & _).
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)
as(tx & log & name & dir & floor & packet & stop & msg & fence & first & initialX &
_ & _ & Data & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FitPacket & _).
destruct(Packets tx log buf msg fence first packet Data FitPacket)as(_ & _ & _ & _ & (_ & (_ & Link) & _) & _).
exact Link.
Qed.
End QPo.

Module QanW.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import Qb1 Qtj Qd4 QT Qah Qd3 Qby Qet QdN Qai Qaf QJ Qac QoI QN QG QOU Qkv.
Open Scope N_scope.

Import QuK QnA Qao QJK Qf9 Qa0 QaL QcI Qb4 QQ QeQ Qax Qae Qad QZ Qak Qa5 Qag Qab Qaa Qav Qcw Qho QbJ QaP.


Import QoF QajW Qaw Qbl Qas Qb2 Qfm Qdr QaQ Qbv Qbb QQD Qbs Qaf QJ QjX QY QbY QbA QbZ QrN QU QaN Qaz QaE.
Import Qja Qhr Qa7.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(function_body guestFn_get_account).


Import Qanv Qi4 Qbh Qs0 Qmd.
Local Definition inside_tx f:=after_builder_name f && after_init_name f.
Local Definition helper_keys:=[sk_key;strlit "journal";strlit "journal_cap"].
Local Example helper_keys_ok:
forallb(fun k=>forallb(Qah.entry_ok k inside_tx)(functions guestAst) &&
keeps_key k inside_tx tx_body && keeps_key k inside_tx receipt_prefix) helper_keys=true.
Proof. vm_compute;reflexivity. Qed.

Definition helper_tables (x:S) body bs pl rows n bo arr:=
exists tx log buf msg fence first,
indexed_transfer_tables x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\
w2n log+journal_bytes<=w2n tx /\
(body=commit ->exists key,has_word x(strlit "addr")key /\count_address x bs tx msg fence first key) /\
(body=lookup ->exists key,has_word x(strlit "addr")key /\count_address x bs tx msg fence first key).

Theorem count_helper_from_tables (start en caller x:S) body bo arr pl rows n bs cell:
code en=guest_table ->block_places start bo pl bs cell ->
count_state start en bo arr pl rows n bs cell ->
FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
reached tx_body en message_continuation caller ->reached receipt_prefix caller body x ->
helper_tables x body bs pl rows n bo arr ->count_helper x body bs pl rows n bo arr.
Proof.
intros C (b & _ & _ & _ & _ & Sw & Wb & _ & Klo & _) State Sk Visit R
(tx & log & buf & msg & fence & first & Tables & Log & End & Keys).
assert(Names:forall k,List.In k helper_keys ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k I;pose proof helper_keys_ok as OK;apply forallb_forall with(x:=k)in OK;[|exact I].
apply andb_true_iff in OK as(Pair & Pre);apply andb_true_iff in Pair as(Closed & Body).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ C _ _ Visit) Pre R)).
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ C Body Visit)). }
pose proof State as((((_ & (idx & hp & key & j & hdr & tab & _ & Key & J & Cap & _ & Gap & Fit & _) & _) & _) & _) & _).
rewrite Sk in Key;injection Key as <-.
rewrite (Names (strlit "journal") ltac:(right;left;reflexivity)),J in Log;injection Log as <-.
exists tx,j,buf,msg,fence,first.
split;[exact Tables|split;[unfold storage_key_order;split;lia|]].
rewrite (Names sk_key ltac:(left;reflexivity)), (Names (strlit "journal") ltac:(right;left;reflexivity)),
(Names (strlit "journal_cap") ltac:(right;right;left;reflexivity)).
split;[exact Sk|];do 5(split;[lia|]);exact(conj J(conj Cap Keys)).
Qed.
End QanW.

Module Qaoo.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.
Import QZH Qgc QfE QbY Qeo.
Import QY QG2 Qfb QagA QaM QjK QiQ Qih.
Import alignment.
Import QvU Qa5 QeY QaL Qb7 Qbu Qbp Qag Qbt Quk QeX Qan QbC Qbo QbG.
Import Qbh Qao Qea QhT.
Import Qalx Qtq QcL Qc8 Qab.
Import QFl Qpd.
Import Qga Qbr Qbb QdV QaV Qbv Qah QcP Qa8 Qaf.
Import Qaa QbX Qkj Qi4 QaG Qay.
Local Abbreviation query:=(function_body guestFn_get_account).
Definition count_query_entry(p:prog 64):=match p with
|DecCall a _ f [Var Local addr] (Seq (If _ (Call _ g []) panLang.Skip) (panLang.Return (Var Local b))) =>
bool_decide(a=strlit "a") &&bool_decide(f=strlit "get_account_optional") &&bool_decide(addr=strlit "addr") &&bool_decide(g=strlit "acct_empty") &&bool_decide(b=strlit "a")
|_=>false end.
Definition count_query_name f:=bool_decide(f=strlit "get_account").
Example count_query_origin:
forallb(declaration_origin count_query_entry count_query_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent count_query_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
count_query_entry query=true /\excludes_site(disallowed_parent count_query_entry(fun _=>false))(fun _=>true)receipt_prefix=true /\
count_query_entry receipt_prefix=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem count_lookup_source {F}(start caller en:state 64 F):
code start=guest_table ->reached QG.entry_call start message_continuation caller ->
reached receipt_prefix caller query en ->reached QG.entry_call start query en.
Proof.
intros C Root At;destruct count_query_origin as(Decl & Parents & Mark & Good & Off).
pose proof(path_code _ _ C _ _ Root)as Cc.
destruct(reached_incoming count_query_entry (fun _=>false)count_query_name Decl Parents receipt_prefix caller en query Cc Good Off At Mark)
as(p & u & Visit & _ & [Bad|(f & args & ls & rt & _ & Here & Enter & ->)]);[discriminate Bad|].
exact(reached_trans _ _ _ _ _ _ Root (before_mark_call_origins tx_merge_marker message_continuation caller p u f args query ls rt Visit Here Enter)).
Qed.
End Qaoo.

Module QdzK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfs Qa0 Q1F.
Import QacN Qfz QfP.
Import Qf9 QlZ Qa0n Qab QaC QY.
Import Qgk QbF QaJ Qaj Qae Qad Qbx.
Import Qba.
Import QgD QkI QwU QCB.
Import Qb1L QaWp Qgv Qdr QZ Qai QaP.
Import Qcwk Qb1 QgE Qc4 Qkv.
Import QcOf QcjJ Qfu QeQ.
Import QXb.
Theorem named_beacon_vectors input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists pub b bo rcs req count logs logdata stable data,
reached QG.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached QG.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
installed_builder_regions b (w2n data+128) /\vector_words b logs logdata 0 16 /\ vector_words b stable data 0 16.
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(both_receipt_vectors_at_builder s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & b & rcs & req & count & logs & logdata & stable & data & Pub & Later & Count & T & Next &
Rcs & Amount & Logs & Logdata & Req & Stable & Fb & Lw & Sw & CountSlot).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(path_clock_bound _ _ _ _ Later);lia) Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes,N.add_assoc in Amount.
pose proof(reached_trans _ _ _ _ _ _ At T)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) U P Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as Arena.
assert(AllFields:output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ destruct Fb as(G & LowB & H & Cells);split;[exact G|split;[exact LowB|split;[exact H|]]].
intros j x [E|I];[injection E as <- <-;split;[lia|exact CountSlot]|exact(Cells _ _ I)]. }
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ bo _ _ Mb Arena AllFields H)as AfterFields;
destruct(returning_builder_regions _ _ (w2n data+128) Mb Arena (proj1(proj2(proj2 Fb))) H)
as(Installed & edge & Floor & _ & _ & Keep) end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
lazymatch type of Keep with forall a, _ ->memory ?fin a=_ =>
assert(Frame:output_publication_frame b fin (strlit "ntx") bo (w2n data+128))
by(split;[intros j w Ne H;unfold has_word;rewrite(discard_call_locals _ _ _ _ ltac:(eassumption));exact H|intros a _ EndA;apply Keep;lia]) end.
destruct(proj1(proj2(proj2 Fb)))as(h & _ & Bound & _);pose proof(w2n_lt h).
eexists pub,_,bo,rcs,req,count,logs,logdata,stable,data;split;[exact Root|split;[exact Count|]];split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|].
refine(conj End(conj Rcs(conj Amount(conj Logs(conj Logdata(conj Req(conj Stable(conj AfterFields(conj Installed(conj _ _)))))))))).
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Lw].
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Sw].
Qed.
End QdzK.

Module QNl.
Import Qak QaP.
Import SourceSemantics.
Import Qav.
Import Qab Qae Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QT QbZ QQ Qai QJ QN QG Qao Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qc4 QRe Qb1 Qn9 QnA Qac2 Qkv.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qr7 QdzK QkI QXb Qaj QU QY Qdr QZ Qba.
Definition allocation_count_at {F}(start b:state 64 F) bo:=
forall pub count,reached QG.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
gas_cell b bo 80=panSem.Word count.

Theorem count_receipt_seeds input ctxt s0 k b bo arr pl rows n bs ws high en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start high ->saved_pair_words QG.entry_call start high ->
reached QG.entry_call start beacon_call_site b ->prior_withdrawal_catalog b bo arr pl rows n bs ws ->
reached QG.entry_call start tx_body en ->high<=clock en ->
encoded_descriptor_seed start b bo arr /\receipt_vector_seed b bs pl rows n bo arr ws /\allocation_count_at start b bo.
Proof.
intros D start U P Rb Cat At T.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(reached_transaction_history_path start en M At)as(init0 & _ & _ & _ & _ & _ & Init0 & Through & _).
pose proof(path_clock_bound _ _ _ _ Through)as InitT.
destruct(before_loop_system_returns input ctxt s0 k init0 high bo 24 D M B U P Init0 ltac:(lia) ltac:(lia))
as(first & z0 & h0 & t0 & First & _ & RunB & _ & _ & Th0 & RunH & Tt0 & _).
pose proof(unique_beacon_call_state start first b (proj1 M) First Rb)as ->.
rewrite(proj2 beacon_call_shape)in RunB.
destruct(open_system_call2 b z0 beacon_args (proj1(path_mapped _ _ _ _ M Rb)) RunB)
as(ls0 & rv0 & fin0 & Done0 & -> & Reach0 & _).
set(sys:=set_locals ls0(dec_clock b))in *.
assert(Rsys:reached beacon_call_site b body sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply reached_trans;[|exact Reach0].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
assert(Tsys:high<=clock sys)by(change(clock h0<=clock fin0)in Th0;pose proof(evaluate_clock _ _ _ _ Done0);pose proof(evaluate_clock _ _ _ _ RunH);lia).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
split.
- exact(first_encoded_descriptor_seed input ctxt s0 k sys high b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat).
- split;[exact(first_receipt_vector_geometry input ctxt s0 k sys high b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)|].
destruct(named_beacon_vectors input ctxt s0 k sys high D Root Tsys U P)
as(pub & b' & out & rcs & req & cnt & logs & data & stable & data' & Pub & Count & At' & _ & _ & _ & _ & _ & _ & _ & (Output & _ & _ & Fields) & _).
pose proof(unique_beacon_call_state start b' b (proj1 M) At' Rb)as ->.
pose proof Cat as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _) & _) & _).
rewrite Output in Bo;injection Bo as <-.
intros q n0 Rq Nq.
pose proof(unique_receipt_allocation start q pub(proj1 M)Rq Pub)as ->.
unfold has_word in Nq,Count;rewrite Count in Nq;injection Nq as <-.
exact(proj2(proj2(Fields 80 cnt (or_introl eq_refl)))).
Qed.

 
Theorem count_vector_order {F}(start b:state 64 F)bs pl rows n bo arr ws rcs:
receipt_vector_seed b bs pl rows n bo arr ws ->allocation_count_at start b bo ->
gas_cell b bo 32=panSem.Word rcs ->
exists raw stable,gas_cell b bo 40=panSem.Word raw /\gas_cell b bo 72=panSem.Word stable /\
(forall pub count,reached QG.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
w2n rcs+w2n count*16+16<=w2n raw) /\w2n arr<=w2n stable.
Proof.
intros (rc & cnt & raw & data & stable & data' & (_ & _ & _ & Fields) & _ & _ & Size & _ & _ & Order & _) Counts Cell.
destruct(Fields 32 rc ltac:(cbn;tauto))as(_ & _ & Rc).
rewrite Rc in Cell;injection Cell as <-.
exists raw,stable;split;[exact(proj2(proj2(Fields 40 raw ltac:(cbn;tauto))))|].
split;[exact(proj2(proj2(Fields 72 stable ltac:(cbn;tauto))))|split;[|lia]].
intros pub count Pub Ntx.
pose proof(Counts pub count Pub Ntx)as E.
rewrite (proj2(proj2(Fields 80 cnt (or_introl eq_refl))))in E;injection E as <-;exact Size.
Qed.
End QNl.

Module Qxe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp3 Qho Qb2 QJH QEV QkP QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKJ QNr.

Import QT5 Qcp QFl QhZ Qta Qi4 Quk.

Import QVa Qpt Qi9 QmF.
Import QU9 Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVd Qbe QbW QbK Qds.
Import QtY QBm.
Import QDs QWu QfU Qku Qfu.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4.

Import QCB Qbm QbX QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QJJ QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.

Import QR3 QPD QJU Qpd Qfu QKq Qoq QOj.

Import QQ6 QL7 Qti.
Import QRG QRW QI2 QaD Qe6.
Import QSG QaB Qme QsB.
Import QaZ QbQ.
Import QJP QcR Qci Qay.
Import Qbq.
Import QTd QVb QDs QFO QaG.
Import QRN QRD QQo QVJ QlU.
Import QIq QRm QTZ QAt QTc Qi4 Qbu ProtectedGlobal QaW Qbh QU0 QVv Qbg QbZ.
Import QRo QH6.
Import HostMemory.
Import QTm Qah.

Import QVK.

Import QUT QWV Qam Qar QeF Qdn QtY QC5 QWt Qk8 Qnz Qm9 QAt QUP QiP.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QwT QsQ QWu QVd.

 
Definition vectors_at (s:S) hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:=
let V:=vector_regions raw rdata rcap stable sdata scap in
heap_ptr_at s hp /\prior_withdrawal_catalog s bo arr pl rows n bs c /\
leaf_table_slot s bo 40 raw /\leaf_table_slot s bo 72 stable /\
vector_fits s raw rdata rn rcap hp /\vector_fits s stable sdata sn scap hp /\
segment_apart raw 24 stable 24 /\segment_apart rdata (8*rcap) stable 24 /\
region_catalog s hp bs bo arr c V /\cache_clear s hp arr V.

Lemma vectors_at_loop (s:S) hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
loop_vectors s bo arr pl rows n bs.
Proof. intros V;exists c,raw,rdata,rn,rcap,stable,sdata,sn,scap,hp;exact V. Qed.

Definition header_word (l a:word 64):=exists off,(off=0 \/off=8 \/off=16) /\a=(l+n2w off)%w.

 
Definition vector_loop_read (s:S)hp bs pl rows n bo arr c raw stable a:=
catalog_read_word s hp bs pl rows n bo arr c a \/a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/
header_word raw a \/header_word stable a.

Lemma cache_rows_in_catalog (s:S)hp bs pl rows n bo arr c a:
cache_row_read s hp bs pl rows n bo arr a ->catalog_read_word s hp bs pl rows n bo arr c a.
Proof.
intros [w W|log buf items tab b len w G B I Sg W];[now apply read_block|].
eapply read_table;[exact(proj1(proj1 G tab I))|exact Sg|exact W|left;eauto 7].
Qed.

 
Definition cache_origin (s t:S)(hp top arr:word 64):=
forall world item,witness_storage_cache t top world item ->
forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
w2n hp<=w2n b \/exists w old,witness_storage_cache s hp w old /\instance_segments old b len.

Lemma vector_fits_keep (s t:S) l data count cap hp top:
(forall a,header_word l a ->memory t a=memory s a) ->w2n hp<=w2n top<=w2n heap_limit ->
vector_fits s l data count cap hp ->vector_fits t l data count cap top.
Proof.
intros Keep Span ((A & B & C) & Pos & Sz & Hd & End);split;[|repeat split;first[assumption|lia]].
unfold vector_words,gas_cell in *;split;[|split];rewrite Keep;try assumption;
match goal with |-header_word l(l+n2w ?o)%w=>exists o;auto end.
Qed.

Lemma vector_regions_fit (s:S) hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap b len:
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
vector_regions raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n hp.
Proof.
intros (_ & _ & _ & _ & (_ & _ & _ & R1 & R2) & (_ & _ & _ & S1 & S2) & _) [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Theorem vectors_at_frame (s t:S) hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:
mapped s ->w2n bs+80<=w2n bo ->
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,vector_loop_read s hp bs pl rows n bo arr c raw stable a ->memory t a=memory s a) ->
cache_origin s t hp top arr ->
vectors_at t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap.
Proof.
intros M Order At Top Span D B Keys Keep Origin.
pose proof(fun b len=>vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
destruct At as(H & Cat & SlotR & SlotS & FitR & FitS & Heads & Tail & (Low & Rows & Index & W) & Cache).
destruct W as(dir & parts & records & zones & buf & floor & W & Protect).
set(V:=vector_regions raw rdata rcap stable sdata scap)in *.
assert(BsHp:w2n bs+80<=w2n hp).
{ assert(R:V raw 24)by(left;auto);pose proof(Low raw 24 R);pose proof(Fit raw 24 R);lia. }
pose proof Cat as(_ & _ & Idx & _).
pose proof W as(Dir & Views & Addr & Range & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
assert(PeerKeep:forall log buf0 items,instance_group s hp (buffer_block_regions bs pl rows n log bo arr buf0)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->instance_ready s hp q ->
forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros;apply Keep;left;apply cache_rows_in_catalog;eapply cache_segment;eassumption. }
assert(HeadKeep:forall a,contained_word bs 80 a ->memory t a=memory s a)
by(intros;apply Keep;left;apply read_block;assumption).
assert(IndexKeep:forall q,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address q)) ->
instance_ready s hp q ->forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a)
by(intros;apply Keep;left;eapply read_table;[eassumption|eassumption|eassumption|right;left;assumption]).
assert(DirKeep:forall b len,directory_read_piece s hp dir parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a)
by(intros;apply Keep;left;eapply read_directory;eassumption).
assert(Name:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
assert(Kin:forall k,List.In k [strlit "journal";strlit "bal_key_buf";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;apply Name;unfold decoder_catalog_globals;cbn[List.In]in I |-*;tauto. }
assert(Next:prior_withdrawal_catalog t bo arr pl rows n bs c).
{ refine(selected_directory_frame s t bo arr pl rows n bs c hp top dir parts records zones buf floor M H Top Span D B
_ _ HeadKeep PeerKeep IndexKeep _ W DirKeep Keys Cat).
- intros off O;apply Keep;left;apply read_payload,O.
- intros off O;apply Keep;left;apply read_output,O.
- intros tab0 Slot arrays Ready b len Sg a I.
destruct Idx as(h1 & log1 & buf0 & items & r & Old1 & _ & _ & _ & _ & _ & R & Group & _).
unfold heap_ptr_at in Old1;rewrite H in Old1;injection Old1 as <-.
destruct(row_binding_member s bs _ items account_index_table R ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & (Cl & Width & Stride)).
assert(In:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:instance_ready s hp peer)by exact(proj1(proj1 Group peer In)).
assert(A:table_address peer=tab0).
{ destruct Cl as(_ & X);change(gas_cell s bs 72=Word(table_address peer))in X;congruence. }
assert(E:address_table tab0 arrays=peer)by(apply(reusable_address_unique s hp hp _ _
(fresh_instance_is_reusable s hp _ Ready)(fresh_instance_is_reusable s hp peer PE));exact(eq_sym A)).
rewrite E in Sg;exact(PeerKeep log1 buf0 items Group R peer In PE b len Sg a I). }
assert(NewDir:catalog_directory t top dir parts records zones).
{ refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M D B Top (proj1 Span)(or_introl eq_refl) _ DirKeep).
apply Kin;cbn;tauto. }
split;[exact Top|split;[exact Next|]].
split;[split;[rewrite D;exact(proj1 SlotR)|unfold gas_cell;rewrite Keep by(right;now left);exact(proj2 SlotR)]|].
split;[split;[rewrite D;exact(proj1 SlotS)|unfold gas_cell;rewrite Keep by(right;right;now left);exact(proj2 SlotS)]|].
split;[apply(vector_fits_keep s t _ _ _ _ hp top);[intros;apply Keep;right;right;right;now left|exact Span|exact FitR]|].
split;[apply(vector_fits_keep s t _ _ _ _ hp top);[intros;apply Keep;do 4 right;assumption|exact Span|exact FitS]|].
split;[exact Heads|split;[exact Tail|split]].
- split;[exact Low|split;[|split]].
+ exact(catalog_rows_keep s t bs pl rows n bo arr c hp _ Cat H D B (fun a R=>Keep a(or_introl(cache_rows_in_catalog _ _ _ _ _ _ _ _ c a R))) Rows).
+ intros r Nm Ready.
destruct Idx as(h1 & log1 & buf0 & items & r0 & Old1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Nm0 & _ & _ & Ready0 & _).
unfold heap_ptr_at in Old1;rewrite H in Old1;injection Old1 as <-.
assert(ReadyT:instance_ready t top r0).
{ destruct Ready0 as(Base & Wd & Wide & Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r0) _ Content (proj1 Span) Wd eq_refl D B _).
intros b len a Seg Word;exact(IndexKeep r0 Nm0 (conj Base(conj Wd(conj Wide Content))) b len Seg a Word). }
assert(E:r=r0).
{ apply(reusable_address_unique t top top r r0 (fresh_instance_is_reusable t top r Ready)(fresh_instance_is_reusable t top r0 ReadyT)).
rewrite(Kin(builder_index_name false))in Nm by(cbn;tauto);rewrite Nm0 in Nm;injection Nm as E;now symmetry. }
subst r;exact(Index r0 Nm0 Ready0).
+ exists dir,parts,records,zones,buf,floor;split;[|exact Protect].
split;[exact NewDir|split;[|split;[exact Addr|split;[lia|]]]].
* refine(proj2(catalog_index_piece_frame s t bs pl rows n bo arr hp top H Top (proj1 Span) _ D B HeadKeep PeerKeep IndexKeep
(Kin _ _)(Kin _ _)(Kin _ _) Idx) parts records zones Views);first[exact BsHp|cbn;tauto].
* split;[rewrite Kin by(cbn;tauto);exact Buf|auto].
- intros world item Live b len Seg High p k In.
destruct(Origin world item Live b len Seg High)as[New|(w & old & Was & Segment)].
+ pose proof(Fit p k In);unfold segment_apart;lia.
+ exact(Cache w old Was b len Segment High p k In).
Qed.
End Qxe.

Module QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp3 Qho Qb2 QJH QEV QkP QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKJ QNr.

Import QT5 Qcp QFl QhZ Qta Qi4 Quk.

Import QVa Qpt Qi9 QmF.
Import QU9 Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVd Qbe QbW QbK Qds.
Import QtY QBm.
Import QDs QWu QfU Qku Qfu.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4.

Import QCB Qbm QbX QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QJJ QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.

Import QR3 QPD QJU Qpd Qfu QKq Qoq QOj.

Import QQ6 QL7 Qti.
Import QRG QRW QI2 QaD Qe6.
Import QSG QaB Qme QsB.
Import QaZ QbQ.
Import QJP QcR Qci Qay.
Import Qbq.
Import QTd QVb QDs QFO QaG.
Import QRN QRD QQo QVJ QlU.
Import QIq QRm QTZ QAt QTc Qi4 Qbu ProtectedGlobal QaW Qbh QU0 QVv Qbg QbZ.
Import QRo QH6.
Import HostMemory.
Import QTm Qah.

Import QVK.

Import QUT QWV Qam Qar QeF Qdn QtY QC5 QWt Qk8 Qnz Qm9 QAt QUP QiP.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QwT QsQ Qxe QYS QcA QmJ QfU Qlg Qbd Qb2 Qe2.

 
Lemma catalog_read_word_above (s:S)hp bs pl rows n bo arr c lo:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs c ->
lo<=w2n pl ->lo<=w2n bo ->w2n bs+80<=w2n bo ->
forall a,catalog_read_word s hp bs pl rows n bo arr c a ->lo<=w2n a.
Proof.
intros H Cat Pl Bo Order a R.
pose proof Cat as((_ & PlLow & PlEnd & _) & (idx & h0 & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & BoEnd & _) &
(h & log & buf & items & r & Ptr & _ & _ & _ & BufLo & BufHi & Bind & Group & _ & Bounds & Name & _ & RLow & RReady & _) & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Small:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Row:forall q,List.In q items ->w2n bs+80<=w2n(table_address q)).
{ intros q In;pose proof(proj1 Group q In)as(Ready & Sep).
assert(Seg:instance_segments q(table_address q)88)by(left;split;reflexivity).
assert(Own:buffer_block_regions bs pl rows n log bo arr buf(n2w 88)(w2n bs+80-88))
by(unfold buffer_block_regions,withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(Sep _ _ _ _ Own Seg)as Apart.
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(proj1 Ready)as Min;unfold sourceBase in Min;lia. }
destruct R as[off O|off O|a I|tab b len a Ready Seg I Which|dir parts records zones floor b len a Dir Views Address Floor Cell Piece I].
- destruct O as[->| ->];rewrite frame_slot_offset by lia;lia.
- destruct O as[->| ->];rewrite frame_slot_offset by lia;lia.
- unfold contained_word in I;lia.
- pose proof(instance_segment_after_header s hp tab Ready b len Seg)as Head.
enough(w2n bs+80<=w2n(table_address tab))by(unfold contained_word in I;lia).
destruct Which as[(log1 & buf1 & xs & G1 & B1 & In)|[Nm|(d & arrays & Slot & ->)]].
+ assert(xs=items)by(exact(bound_instance_list_unique s hp hp bs _ xs items B1 Bind
(fun q Q=>proj1(proj1 G1 q Q))(fun q Q=>proj1(proj1 Group q Q)))).
subst xs;exact(Row tab In).
+ rewrite Name in Nm;injection Nm as E;rewrite <-E;lia.
+ destruct(row_binding_member s bs _ items account_index_table Bind ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & ((_ & X) & _)).
change(gas_cell s bs 72=Word(table_address peer))in X;rewrite X in Slot;injection Slot as E.
change(table_address(address_table d arrays))with d;rewrite <-E.
apply Row;rewrite Formula;apply in_or_app;right;now left.
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address b len Piece).
unfold contained_word in I;lia.
Qed.

 
Lemma entry_cache_origin (start s t:S)hp top bs arr:
entry_cache start s bs arr ->heap_ptr_at s hp ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bs \/w2n arr+128<=w2n a ->memory t a=memory s a) ->
cache_origin s t hp top arr.
Proof.
intros (h & world & item & Ptr & Work & Cache & Place & Gap) H Grow D B Name Keep w q Live b len Seg High.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Next:witness_storage_cache t top world item).
{ refine(cache_regions_frame s t hp top world item Cache Grow Name D B _).
intros p k a Reg [L R];specialize(Fit p k Reg);apply Keep;[|lia|].
- destruct Reg as[(-> & ->)|Sg];[lia|].
pose proof(instance_segment_after_header s hp item Ready p k Sg);lia.
- destruct Reg as[(-> & ->)|Sg];[left;lia|destruct(Gap p k Sg)as[E|(E & _)];lia]. }
destruct Next as(W1 & (_ & S1) & _ & _ & R1).
destruct Live as(W2 & (_ & S2) & _ & _ & R2).
rewrite W1 in W2;injection W2 as <-;rewrite S1 in S2;injection S2 as E.
assert(q=item)by exact(reusable_address_unique t top top q item (fresh_instance_is_reusable t top q R2)
(fresh_instance_is_reusable t top item R1)(eq_sym E)).
subst q;right;exists world,item;exact(conj Cache Seg).
Qed.

Theorem vectors_at_window (start s t:S) hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (hit:word 64->Prop):
mapped s ->w2n bs+80<=w2n bo ->w2n sponge_frontier<=w2n pl ->
entry_cache start s bs arr ->
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~hit a ->memory t a=memory s a) ->
(forall a,hit a ->w2n bo<=w2n a /\w2n a+8<=w2n arr) ->
(forall a,hit a ->~vector_loop_read s hp bs pl rows n bo arr c raw stable a) ->
vectors_at t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap /\
forall P,represented_rows s bs P ->represented_rows t bs P.
Proof.
intros M Order Front Live At Top Span D B Keys Ws Keep Where Miss.
pose proof(fun b len=>vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H & Cat & _ & _ & _ & _ & _ & _ & (Low & _) & _).
assert(PlBs:w2n pl+64<=w2n bs)by(pose proof Cat as((_ & _ & E & _) & _);exact E).
assert(Raw:vector_regions raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:vector_regions raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Low _ _ Raw);pose proof(Low _ _ Stb);pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb).
assert(Hd:forall l a,w2n bo+88<=w2n l ->w2n l+24<=w2n hp ->header_word l a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp).
{ intros l a Lo Hi (off & O & ->);destruct O as[->|[->| ->]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Reads:forall a,vector_loop_read s hp bs pl rows n bo arr c raw stable a ->memory t a=memory s a).
{ intros a R;enough(w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp)by(apply Keep;[tauto|tauto|exact(fun X=>Miss a X R)]).
destruct R as[R|[->|[->|[R|R]]]].
+ split;[exact(catalog_read_word_above s hp bs pl rows n bo arr c _ H Cat Front ltac:(lia) Order a R)|
exact(catalog_read_word_below s hp bs pl rows n bo arr c H Cat a R)].
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ exact(Hd raw a ltac:(lia) ltac:(lia) R).
+ exact(Hd stable a ltac:(lia) ltac:(lia) R). }
split.
2:{ intros P;exact(catalog_rows_keep s t bs pl rows n bo arr c hp P Cat H D B
(fun a R=>Reads a(or_introl(cache_rows_in_catalog _ _ _ _ _ _ _ _ c a R)))). }
refine(vectors_at_frame s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap M Order At Top Span D B Keys Reads _).
- refine(entry_cache_origin start s t hp top bs arr Live H (proj1 Span) D B Ws _).
intros a Lo Hi Off;apply Keep;[exact Lo|exact Hi|intro X;pose proof(Where a X);lia].
Qed.

 
Corollary vectors_at_heap (start s t:S) hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:
mapped s ->w2n bs+80<=w2n bo ->w2n sponge_frontier<=w2n pl ->
entry_cache start s bs arr ->
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
vectors_at t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap /\
forall P,represented_rows s bs P ->represented_rows t bs P.
Proof.
intros M O P L A T Sp D B K W Keep.
refine(vectors_at_window start s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (fun _=>False)
M O P L A T Sp D B K W (fun a X Y _=>Keep a X Y) _ _);intros a [].
Qed.
End QY7.

Module QZg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp3 Qho Qb2 QJH QEV QkP QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKJ QNr.

Import QT5 Qcp QFl QhZ Qta Qi4 Quk.

Import QVa Qpt Qi9 QmF.
Import QU9 Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVd Qbe QbW QbK Qds.
Import QtY QBm.
Import QDs QWu QfU Qku Qfu.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4.

Import QCB Qbm QbX QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QJJ QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.

Import QR3 QPD QJU Qpd Qfu QKq Qoq QOj.

Import QQ6 QL7 Qti.
Import QRG QRW QI2 QaD Qe6.
Import QSG QaB Qme QsB.
Import QaZ QbQ.
Import QJP QcR Qci Qay.
Import Qbq.
Import QTd QVb QDs QFO QaG.
Import QRN QRD QQo QVJ QlU.
Import QIq QRm QTZ QAt QTc Qi4 Qbu ProtectedGlobal QaW Qbh QU0 QVv Qbg QbZ.
Import QRo QH6.
Import HostMemory.
Import QTm Qah.

Import QVK.

Import QUT QWV Qam Qar QeF Qdn QtY QC5 QWt Qk8 Qnz Qm9 QAt QUP QiP.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QwT QsQ Qxe QY7 QfU Qlg Qbd Qb2 Qe2 Qku QFl QT5 Qi4 QWk.

Lemma store_misses (s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (dst:word 64):
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->w2n bs+80<=w2n bo ->
w2n bo<=w2n dst ->w2n dst+8<=w2n arr ->
(forall off,List.In off [40;56;64;72] ->dst<>(bo+n2w off)%w) ->
~header_word raw dst ->~header_word stable dst ->
represented_rows s bs (fun items=>forall r,List.In r items ->forall b len,instance_segments r b len ->~contained_word b len dst) ->
~vector_loop_read s hp bs pl rows n bo arr c raw stable dst.
Proof.
intros (H & Cat & _) Order Lo Hi Slots Raw Stb Rows R.
pose proof Cat as((_ & PlLow & PlEnd & _) & _ &
(h & log & buf & items & r & Ptr & _ & _ & _ & BufLo & BufHi & Bind & Group & _ & Bounds & Name & _ & RLow & RReady & _) & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Peer:forall q,List.In q items ->forall b len,instance_segments q b len ->~contained_word b len dst)
by(exact(Rows hp items Bind (fun q Q=>proj1(proj1 Group q Q)))).
destruct R as[R|[E|[E|[E|E]]]];[|exact(Slots 40 ltac:(cbn;tauto) E)|exact(Slots 72 ltac:(cbn;tauto) E)|exact(Raw E)|exact(Stb E)].
remember dst as a eqn:Ea.
destruct R as[off O|off O|a I|tab b len a Ready Seg I Which|dir parts records zones floor b len a Dir Views Address Floor Cell Piece I].
- assert(w2n(pl+n2w off)%w=w2n pl+off)by(apply frame_slot_offset;pose proof(w2n_lt bs);lia);lia.
- refine(Slots off _ eq_refl);destruct O as[->| ->];cbn;tauto.
- unfold contained_word in I;lia.
- destruct Which as[(log1 & buf1 & xs & G1 & B1 & In)|[Nm|(d & arrays & Slot & ->)]].
+ assert(xs=items)by(exact(bound_instance_list_unique s hp hp bs _ xs items B1 Bind
(fun q Q=>proj1(proj1 G1 q Q))(fun q Q=>proj1(proj1 Group q Q)))).
subst xs;exact(Peer tab In b len Seg I).
+ rewrite Name in Nm;injection Nm as E.
pose proof(instance_segment_after_header s hp tab Ready b len Seg)as Head.
rewrite <-E in Head;unfold contained_word in I;lia.
+ destruct(row_binding_member s bs _ items account_index_table Bind ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & ((_ & X) & _)).
change(gas_cell s bs 72=Word(table_address peer))in X;rewrite X in Slot;injection Slot as E.
assert(In:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(Q:address_table d arrays=peer)by(apply(reusable_address_unique s hp hp _ _
(fresh_instance_is_reusable s hp _ Ready)(fresh_instance_is_reusable s hp peer (proj1(proj1 Group peer In))));exact(eq_sym E)).
rewrite Q in Seg;exact(Peer peer In b len Seg I).
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address b len Piece).
unfold contained_word in I;lia.
Qed.

Lemma header_word_range (l a:word 64):w2n l+24<=dimword 64 ->header_word l a ->w2n l<=w2n a /\w2n a+8<=w2n l+24.
Proof. intros B (off & O & ->);destruct O as[->|[->| ->]];rewrite frame_slot_offset by lia;lia. Qed.

 
Theorem counter_keeps_vectors (start s t:S) hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap p r:
mapped s ->w2n bs+80<=w2n bo ->w2n sponge_frontier<=w2n pl ->w2n heap_limit>=w2n hp ->
List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_block_store p=true ->
entry_cache start s bs arr ->
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
evaluate(p,s)=(r,t) ->gas_cell t bo 32=gas_cell s bo 32 /\vectors_at t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap /\
forall P,represented_rows s bs P ->represented_rows t bs P.
Proof.
intros M Order Front Limit In Site Live At Run.
assert(Member:List.In p(filter receipt_block_store(invariant_sites receipt_leaf receipt_prefix)))by(apply filter_In;auto).
rewrite receipt_counter_sites_checked in Member;apply in_map_iff in Member as([off name] & <- & Choice).
assert(Small:List.In off [0;8;16;48])
by(cbn[receipt_counters List.In]in Choice;destruct Choice as[E|[E|[E|[E|[]]]]];injection E as <- <-;cbn;tauto).
pose proof(fun b len=>vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H & Cat & _ & _ & _ & _ & _ & _ & (Low & _) & _).
pose proof Cat as(_ & (idx & h & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & BoArr & (Bo & _) & _) & Ix & _).
destruct(receipt_counter_write s t bo off name r Bo Run)as(G & Word).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Fits:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Dst:w2n(bo+n2w off)%w=w2n bo+off)
by(cbn in Small;apply frame_slot_offset;lia).
assert(Raw:vector_regions raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:vector_regions raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Low _ _ Raw);pose proof(Low _ _ Stb);pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb).
pose proof(w2n_lt hp)as HpB.
assert(Bound:off<=48)by(cbn in Small;lia).
split.
{ unfold gas_cell;apply Word;intro E;apply(f_equal w2n)in E;rewrite Dst,frame_slot_offset in E by lia;cbn in Small;lia. }
refine(vectors_at_window start s t hp hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (fun a=>a=(bo+n2w off)%w)
M Order Front Live At ltac:(unfold heap_ptr_at;rewrite G;exact H) ltac:(lia) D B (fun k _=>f_equal(fun g=>FLOOKUP g k)G)
(f_equal(fun g=>FLOOKUP g (strlit "ws"))G) (fun a _ _ Ne=>Word a Ne) _ _).
- intros a ->;rewrite Dst;lia.
- intros a ->;refine(store_misses s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap _ At Order _ _ _ _ _ _);[rewrite Dst;lia|rewrite Dst;lia| | | |].
+ intros o O E;apply(f_equal w2n)in E;rewrite Dst,frame_slot_offset in E by(cbn in O;lia).
cbn in Small,O;lia.
+ intro X;pose proof(header_word_range raw _ ltac:(lia) X);lia.
+ intro X;pose proof(header_word_range stable _ ltac:(lia) X);lia.
+ destruct Ix as(h1 & log & buf & items & q & Ptr & _ & _ & _ & _ & _ & Bind & Group & _).
intros h2 xs Bx Rx x Ix b len Seg I.
assert(xs=items)by(exact(bound_instance_list_unique s h2 h1 bs _ xs items Bx Bind Rx(fun q Q=>proj1(proj1 Group q Q)))).
subst xs.
assert(Own:buffer_block_regions bs pl rows n log bo arr buf bo 72)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
pose proof(proj2(proj1 Group x Ix) _ _ _ _ Own Seg)as Apart.
unfold segment_apart in Apart;unfold contained_word in I;lia.
Qed.

 
Theorem descriptor_keeps_vectors (start s t:S) hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (dst:word 64):
mapped s ->w2n bs+80<=w2n bo ->w2n sponge_frontier<=w2n pl ->w2n heap_limit>=w2n hp ->
entry_cache start s bs arr ->block_receipt_rows s bs bo arr ->
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->
segment_apart raw 24 dst 8 ->segment_apart stable 24 dst 8 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall a,a<>dst ->memory t a=memory s a) ->
vectors_at t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap /\
forall P,represented_rows s bs P ->represented_rows t bs P.
Proof.
intros M Order Front Limit Live Sep At Lo Hi Ra Sa G D B Word.
pose proof(fun b len=>vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H & _).
assert(Raw:vector_regions raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:vector_regions raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb);pose proof(w2n_lt hp);pose proof(w2n_lt arr).
refine(vectors_at_window start s t hp hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (fun a=>a=dst)
M Order Front Live At ltac:(unfold heap_ptr_at;rewrite G;exact H) ltac:(lia) D B (fun k _=>f_equal(fun g=>FLOOKUP g k)G)
(f_equal(fun g=>FLOOKUP g (strlit "ws"))G) (fun a _ _ Ne=>Word a Ne) _ _).
- intros a ->;lia.
- intros a ->;refine(store_misses s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap _ At Order _ _ _ _ _ _);[lia|lia| | | |].
+ intros o O E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(cbn in O;lia);cbn in O;lia.
+ intro X;pose proof(header_word_range raw _ ltac:(lia) X);unfold segment_apart in Ra;lia.
+ intro X;pose proof(header_word_range stable _ ltac:(lia) X);unfold segment_apart in Sa;lia.
+ intros h xs Bx Rx x Ix b len Seg I;pose proof(Sep h xs Bx Rx x Ix b len Seg)as Apart.
unfold segment_apart,receipt_region_size in Apart;unfold contained_word in I;lia.
Qed.
End QZg.

Module Qsg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp3 Qho Qb2 QJH QEV QkP QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKJ QNr.

Import QT5 Qcp QFl QhZ Qta Qi4 Quk.

Import QVa Qpt Qi9 QmF.
Import QU9 Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVd Qbe QbW QbK Qds.
Import QtY QBm.
Import QDs QWu QfU Qku Qfu.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4.

Import QCB Qbm QbX QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QJJ QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.

Import QR3 QPD QJU Qpd Qfu QKq Qoq QOj.

Import QQ6 QL7 Qti.
Import QRG QRW QI2 QaD Qe6.
Import QSG QaB Qme QsB.
Import QaZ QbQ.
Import QJP QcR Qci Qay.
Import Qbq.
Import QTd QVb QDs QFO QaG.
Import QRN QRD QQo QVJ QlU.
Import QIq QRm QTZ QAt QTc Qi4 Qbu ProtectedGlobal QaW Qbh QU0 QVv Qbg QbZ.
Import QRo QH6.
Import HostMemory.
Import QTm Qah.

Import QVK.

Import QUT QWV Qam Qar QeF Qdn QtY QC5 QWt Qk8 Qnz Qm9 QAt QUP QiP.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QwT QsQ Qxe QY7 QZg QfU Qku QFl QT5 QY5 QYR Qi4 QWk Qxi QYB QIq QRo QwE QLX QTH QY6 QUm QYw QNW QwP Qqq QYS QVf QeX Qbt QbC Qa4 QTZ Qag Qbp Qcx QRD QJU Qap Qsx Qbo Qah Qay ProtectedGlobal.

 
Fixpoint loop_sites(p:prog 64):list(prog 64):=
if raw_loop_parent p then [] else match p with
|Seq a b=>invariant_sites before_leaf a++loop_sites b
|Dec _ _ _ b=>loop_sites b
|DecCall _ _ _ _ b=>p::loop_sites b
|_=>[] end.
Definition field_store high:prog 64:=panLang.Store(receipt_field_address high)(receipt_field_source high).
Definition call_other name(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>negb(bool_decide(f=name))|_=>true end.
Example loop_sites_checked:
filter receipt_store(loop_sites receipt_prefix)=
filter receipt_block_store(invariant_sites receipt_leaf receipt_prefix)++[field_store false;field_store true] /\
forallb(call_other(strlit "clear_account_preserving_balance"))(loop_sites receipt_prefix)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma loop_spine (root:prog 64)(s:S)(P:S->Prop) p:
mapped s ->(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
before_loop_check p=true ->
(forall q,List.In q(loop_sites p) ->receipt_leaf q=true ->preserves_phrase root s P q) ->
(forall q f args,List.In q(loop_sites p) ->no_push f=true ->calls_here q f args ->preserves_invocation root s P q f args) ->
spine_ok root s P raw_loop_parent p.
Proof.
intros M Transfer;induction p;cbn [before_loop_check spine_ok loop_sites];
lazymatch goal with |-context[if raw_loop_parent ?q then _ else _]=>destruct(raw_loop_parent q)eqn:Mark;[intros;exact Logic.I|]end;
rewrite Bool.andb_true_iff;intros(Off & Check) Leaf Call;try discriminate Check.
- exact(IHp Check Leaf Call).
- apply Bool.andb_true_iff in Check as(A & B);apply Bool.andb_true_iff in A as(Run & Plain);split.
+ refine(framed_sites_sound root s P Transfer before_leaf p1 _ no_push _ M Run).
* intros q In L;apply Leaf;[apply in_or_app;now left|].
rewrite forallb_forall in Plain;specialize(Plain q In);unfold simple_site in Plain;now rewrite L in Plain.
* intros;eapply Call;try eassumption;apply in_or_app;now left.
+ apply IHp2;[exact B|intros;apply Leaf;auto;apply in_or_app;now right|intros;eapply Call;try eassumption;apply in_or_app;now right].
- apply Bool.andb_true_iff in Check as(A & B);split.
+ eapply Call;[now left|exact A|split;reflexivity].
+ apply IHp;[exact B|intros;apply Leaf;auto;now right|intros;eapply Call;try eassumption;now right].
Qed.

Lemma spine_ok_mapped (root:prog 64)(s:S)(P:S->Prop):mapped s ->
forall mark p,spine_ok root s P mark p ->spine_ok root s(fun v=>mapped v /\P v)mark p.
Proof.
intros M mark.
assert(Ev:forall p(x:S)r y,mapped x ->evaluate(p,x)=(r,y) ->mapped y).
{ intros p x r y (C & D) E;destruct(evaluate_invariants _ _ _ _ E)as(Da & _ & _ & _ & _ & _ & Co & _).
split;[rewrite Co;exact C|rewrite Da;exact D]. }
induction p;cbn [spine_ok];
lazymatch goal with |-context[if mark ?q then _ else _]=>destruct(mark q);[tauto|]|_=>idtac end;try tauto;
try(intros (A & B);split;[|auto]);try auto.
- intros x r y At (Mx & I) E Flow;split;[exact(Ev _ _ _ _ Mx E)|exact(A x r y At I E Flow)].
- intros x b ls rt r y At (Mx & I) Enter E Flow;split;[exact(Ev b (set_locals ls(dec_clock x)) r y Mx E)|exact(A x b ls rt r y At I Enter E Flow)].
Qed.

Section Prefix.
Context (start caller:S)(bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs:word 64).
Definition loop_ready (u:S):=
entry_cache start u bs arr /\exists hp,w2n hp<=w2n heap_limit /\
vectors_at u hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap /\
block_receipt_rows u bs bo arr /\gas_cell u bo 32=Word rcs.

Hypothesis Mapped:mapped caller.
Hypothesis Order:w2n bs+80<=w2n bo.
Hypothesis Front:w2n sponge_frontier<=w2n pl.

Lemma ready_heap (s t:S) hp top:
mapped s ->loop_ready s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->loop_ready t.
Proof.
intros M (Live & h & Lim & At & Rows & Slot) H T Span D B K W Keep.
pose proof At as(Ptr & Cat & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Cat as((_ & _ & PlBs & _) & _).
destruct(vectors_at_heap start s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap M Order Front Live At T Span D B K W Keep)
as(Next & Row).
split;[exact(sponge_entry_cache start s t bs pl rows n bo arr c hp top Cat ltac:(lia) H T (proj1 Span) D B W Keep Live)|].
exists top;split;[exact(proj2 Span)|split;[exact Next|split;[exact(Row _ Rows)|]]].
pose proof(vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw 24 At (or_introl(conj eq_refl eq_refl))).
pose proof At as(_ & _ & _ & _ & _ & _ & _ & _ & (Low & _) & _).
pose proof(Low raw 24 (or_introl(conj eq_refl eq_refl))).
unfold gas_cell in *;rewrite Keep;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma ready_transfer (s t:S):
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->loop_ready s ->loop_ready t.
Proof.
intros M E D B R;pose proof R as(_ & hp & Lim & (H & _) & _).
pose proof(f_equal snd E:globals t=globals s)as G;pose proof(f_equal fst E:memory t=memory s)as W.
refine(ready_heap s t hp hp M R H _ (conj(N.le_refl _)Lim) D B _ _ _);unfold heap_ptr_at;intros;rewrite ?G,?W;auto.
Qed.

Lemma ready_list p args:calls_here p(strlit "lst_new")args ->
preserves_invocation receipt_prefix caller loop_ready p(strlit "lst_new")args.
Proof.
intros _ u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu;pose proof Enter as(vs & A & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(ready_transfer u en Mu eq_refl eq_refl eq_refl Live)as Re.
pose proof Re as(_ & hp & Lim & (H & _) & _).
destruct list_catalog_checks as(Marks & Heap & No & Keys).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
assert(Resume:heap_resumes r)by(destruct r as[[| | | | | |]|];cbn in Done|-*;tauto).
destruct(resuming_marked_heap_floor _ en v (w2n hp) r (proj1 Mu) Marks Heap No
(ex_intro _ hp(conj H(conj (N.le_refl _) Lim))) E Resume)as(top & Next & Span).
refine(ready_heap en v hp top Mu Re H Next Span D Byte _ _ (fun a _ End=>fresh_list_keeps_cell en v hp r a Mu H Lim End E)).
- intros k InK;rewrite List.forallb_forall in Keys;specialize(Keys k InK);apply Bool.andb_true_iff in Keys as(C & B).
exact(run_keeps_key _ _ C (_,en)(proj1 Mu) B r v E).
- assert(K:forallb(Qah.entry_ok(strlit "ws")list_alloc_name)(functions guestAst) &&
keeps_key(strlit "ws")list_alloc_name(function_body guestFn_lst_new)=true)by(vm_compute;reflexivity).
apply Bool.andb_true_iff in K as(C & B);exact(run_keeps_key _ _ C (_,en)(proj1 Mu) B r v E).
Qed.

Lemma ready_division (s t:S)args b ls sh r:
mapped s ->QJ.entry_call s(strlit "udiv_small5")args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->loop_ready s ->loop_ready t.
Proof.
intros M Enter Run Ready;pose proof Ready as(_ & hp & Lim & (H & _) & _).
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores s _ _ _ _ _ (proj1 M) Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock s))in *.
assert(Mem:forall a,memory t a=memory s a).
{ intros a;refine(run_memory_cell b en a (proj1 M) _ (b,en)(reached_root _ _)(checked_callee s _ _ _ _ _ (proj1 M) Enter) r t Run).
split;intros;exfalso;match goal with X:reached b en ?q ?st |- _=>
pose proof(excluded_reach _ _ division_has_no_guest_stores b en q st (proj1 M) Ex X)as Bad;discriminate Bad end. }
assert(Closed:forallb(fun k=>forallb(Qah.entry_ok k division_routines)(functions guestAst))
(strlit "heap_ptr"::strlit "ws"::decoder_catalog_globals)=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in Closed.
assert(Keys:forall k,List.In k(strlit "heap_ptr"::strlit "ws"::decoder_catalog_globals) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof(Closed k In)as Q.
exact(run_keeps_key k division_routines Q (b,en)(proj1 M)(allowed_callee k division_routines Q s _ _ _ _ _ (proj1 M) Enter eq_refl) r t Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(ready_heap s t hp hp M Ready H _ (conj(N.le_refl _)Lim) Dom Byte (fun k In=>Keys k(or_intror(or_intror In)))
(Keys _ (or_intror(or_introl eq_refl))) (fun a _ _=>Mem a)).
unfold heap_ptr_at;rewrite Keys by(now left);exact H.
Qed.

Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Lemma ready_encoder p args:calls_here p(strlit "encode_receipt")args ->
preserves_invocation receipt_prefix caller loop_ready p(strlit "encode_receipt")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu;pose proof Enter as(vs & A & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(Re:reached receipt_prefix caller(function_body guestFn_encode_receipt)en).
{ eapply reached_child;[exact At|];destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Done;subst tag;exfalso;exact(encoder_no_error u args ls rt err v (proj1 Mu) Enter E). }
pose proof(ready_transfer u en Mu eq_refl eq_refl eq_refl Live)as Ready.
pose proof Ready as(_ & hp & Lim & (H & _) & _).
destruct encoder_catalog_checks as(Marks & Heap & No & Keys).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct(resuming_marked_heap_floor _ en v (w2n hp) _ (proj1 Mu) Marks Heap No
(ex_intro _ hp(conj H(conj (N.le_refl _) Lim))) E Logic.I)as(top & Next & Span).
refine(ready_heap en v hp top Mu Ready H Next Span D Byte _ _
(encoded_receipt_frame en v hp _ _ _ rv Mu H Lim (encoder_entry_layout caller Mapped en Re Scratch) E)).
- intros k InK;rewrite List.forallb_forall in Keys;specialize(Keys k InK);apply Bool.andb_true_iff in Keys as(C & B).
exact(run_keeps_key _ _ C (_,en)(proj1 Mu) B _ v E).
- pose proof encoder_cache_key as K;apply Bool.andb_true_iff in K as(C & B).
exact(run_keeps_key _ _ C (_,en)(proj1 Mu) B _ v E).
Qed.

 
Definition descriptor_sites:=forall high u,reached receipt_prefix caller(field_store high)u ->
exists j,has_word u(strlit "index")(n2w j) /\w2n rcs+16*j+16<=w2n arr /\
w2n rcs+16*j+16<=w2n raw /\w2n rcs+16*j+16<=w2n stable.
Hypothesis Array:w2n bo+88<=w2n rcs.
Hypothesis Sites:descriptor_sites.

Lemma ready_field high:preserves_phrase receipt_prefix caller loop_ready(field_store high).
Proof.
intros u r t At Live Run Flow.
destruct(Sites high u At)as(j & Id & Ja & Jr & Js).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu.
assert(Member:List.In(receipt_field_address high,receipt_field_source high)remaining_receipt_stores)
by(destruct high;unfold receipt_field_source;cbn[remaining_receipt_stores List.In];auto).
unfold field_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u(receipt_field_address high))as[[[dst]| |]|]eqn:A;try solve[injection Run as _ <-;exact Live].
destruct(eval u(receipt_field_source high))as[v|]eqn:E;[|injection Run as _ <-;exact Live].
destruct(remaining_receipt_store_shape caller u _ _ v (proj1 Mapped) At Member E)as[q ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)));injection Run as _ <-;[|exact Live].
destruct Live as(Cache & hp & Lim & V & Rows & Slot).
pose proof V as(H & Cat & _).
pose proof Cat as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & BoArr & (Bo & _) & _) & _).
destruct(receipt_field_value high u j dst Id A)as(owner & ptr & Bu & Field & Addr).
rewrite Bo in Bu;injection Bu as <-;rewrite Slot in Field;injection Field as <-.
pose proof(w2n_lt arr).
assert(Dst:w2n dst=w2n rcs+(16*j+(if high then 8 else 0)))by(rewrite Addr;apply frame_slot_offset;destruct high;lia).
match goal with |-loop_ready ?fin=>set(t:=fin)in * end.
assert(Word:forall a,a<>dst ->memory t a=memory u a).
{ intros a Ne;unfold t;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|_];[congruence|reflexivity]. }
assert(Range:w2n bo+88<=w2n dst /\w2n dst+8<=w2n arr)by(destruct high;lia).
destruct(descriptor_keeps_vectors start u t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap dst
Mu Order Front ltac:(lia) Cache Rows V ltac:(lia) ltac:(lia) ltac:(unfold segment_apart;destruct high;lia)
ltac:(unfold segment_apart;destruct high;lia) eq_refl eq_refl eq_refl Word)as(Next & Row).
split.
- refine(descriptor_cache_frame start u t bs pl rows n bo arr c hp hp Cat H H (N.le_refl _) Rows Order ltac:(lia) eq_refl eq_refl eq_refl _ Cache).
intros a _ Out;apply Word;intros ->;lia.
- exists hp;split;[exact Lim|split;[exact Next|split;[exact(Row _ Rows)|]]].
unfold gas_cell in *;rewrite Word;[exact Slot|].
intro X;apply(f_equal w2n)in X;rewrite frame_slot_offset in X by lia;lia.
Qed.

Lemma ready_counter p:List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_block_store p=true ->
preserves_phrase receipt_prefix caller loop_ready p.
Proof.
intros In Store u r t At Live Run Flow;pose proof(path_mapped _ _ _ _ Mapped At)as Mu.
destruct Live as(Cache & hp & Lim & V & Rows & Slot).
pose proof V as(H & Cat & _).
pose proof Cat as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & BoArr & _) & _).
destruct(counter_keeps_vectors start u t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap p r
Mu Order Front ltac:(lia) In Store Cache V Run)as(Cell & Next & Row).
split;[exact(receipt_counter_cache start u t bo arr pl rows n bs c p r In Store Cat Order BoArr Run Cache)|].
exists hp;split;[exact Lim|split;[exact Next|split;[exact(Row _ Rows)|now rewrite Cell]]].
Qed.

 





End Prefix.

 
End Qsg.

Module QXW.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qas QY QT QAf QU QZ QaE QOZ QQ QRU Qab Qbd QJ QbK QWF QXw QPs Qhq QxG QaH QML QN Qar QtX QaJ Qad Qgy QyN.
Import QcZP QhW Qac Qag Qam QT6 Qb0 QaR Qbi Qtg.
Import QG0 Q06 Qof.
Import QHd QEM Qzs Qw7 QaRI.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation js := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.




Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Definition clear_account_key {F}(t:state 64 F)tx key:=
exists hp r,heap_ptr_at t hp /\gas_cell t tx 16=Word(table_address r) /\
truncate_row t hp r /\resident_read_key hp r key.

Theorem credit_index_clear {F}(s t:state 64 F)bo saved ret key bs tx:
mapped s ->credit_clear_journal s bo ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
credit_index_state s bs tx key ->
evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->joint_credit bo saved s ->
clear_account_key t tx key ->
joint_credit bo saved t /\bound_credit_index t bs tx key.
Proof.
intros M Pack Bg Tg (Ix & Floor & Links & _) Run Live Query.
pose proof Pack as(base & pl & rows & n & arr & other & log & buf & msg & fence & first & Tables & Before & After & Gap & J & Cap & Order & Key & Buffer).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bg in Bs;injection Bs as <-;rewrite Tg in Ts;injection Ts as <-.
split.
- refine(credit_clear s t bo saved ret M Pack _ Run Live).
intros b x B X;rewrite Bg in B;injection B as <-;rewrite Tg in X;injection X as <-.
exact(conj Ix(conj Floor Links)).
- destruct(returning_indexed_storage_clear s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ret
M Tables Ix Floor Links Order Key Before After J Cap Run)as(Final & Reads & New & Linked & _).
destruct Final as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NewB & NewT & _).
exact(conj NewB(conj NewT(conj Reads(conj New(conj Linked Query))))).
Qed.

Definition credit_commit_seed {F}(entry:state 64 F) bo saved:=
exists bs tx key,credit_index_inputs entry bs tx key /\
forall u v value,reached commit entry clear_storage u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
joint_credit bo saved u ->credit_clear_journal u bo ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
credit_index_state u bs tx key ->clear_account_key v tx key.
End QXW.

Module QcEO.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import finite_map.
Import Qaw QY Qh3 QZ Qag QbK QXW QPs Qbi QaH QML QaqP QN Qam Qar QaJ Qad QaR Qd1 Qb0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Definition account_row:=Build_record_table 16 20 24 32.

Lemma clear_key_data {F}(s t:state 64 F)tx key:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
clear_account_key s tx key ->clear_account_key t tx key.
Proof.
intros D M B (hp & r & H & Slot & Row & Q).
pose proof(f_equal fst D:memory t=memory s)as Mem.
exists hp,r;split;[unfold heap_ptr_at;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[unfold gas_cell;now rewrite Mem|exact(conj(truncate_row_data s t hp r Mem M B Row) Q)].
Qed.

 
Lemma clear_key_segments {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key
(region:word 64->N->Prop):
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall r,gas_cell s tx 16=Word(table_address r) ->reusable_instance_ready s hp r ->
apart_from owns r ->(forall b n c k,instance_segments r b n ->region c k ->segment_apart b n c k)) ->
gas_cell t tx 16=gas_cell s tx 16 ->
(forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,region c k ->segment_apart b len c k) ->contained_word b len a ->memory t a=memory s a) ->
clear_account_key s tx key ->clear_account_key t tx key.
Proof.
intros owns Tables Ptr Stop Grow Domain Byte Apart Field Write (h & r & H & Slot & Row & Q).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop,r;split;[exact Stop|split;[now rewrite Field|split;[|exact(widen_resident_read_key hp stop r key Q Grow)]]].
apply(widen_truncate_row t hp stop r Grow).
refine(truncate_row_segments s t hp r Row Domain Byte _).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
account_row _ Tables ltac:(right;left;reflexivity) Slot)as(top & actual & Top & _ & Id & _ & Ready & Sep).
assert(Eq:actual=r)by exact(reusable_address_unique s top hp actual r Ready(proj1 Row)Id).
subst actual.
intros b len a Seg Cell.
pose proof Row as((Base & Width & Wide & Contents) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & End).
refine(Write b len a Low Len End _ Cell).
intros d l D;exact(Apart r Slot (proj1 Row) Sep _ _ _ _ Seg D).
Qed.

Lemma clear_key_owned {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key base size:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
message_table_regions bs pl rows n bo arr tx log builder fence first base size ->
w2n base+size<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+size<=w2n a) ->
memory t a=memory s a) ->
clear_account_key s tx key ->clear_account_key t tx key.
Proof.
intros R H N Grow D B Own Low W.
refine(clear_key_segments s t bs pl rows n bo arr tx log builder msg fence first hp stop key
(fun c l=>c=base /\l=size) R H N Grow D B _ _ _).
- intros r _ _ Apart b len c k Seg [-> ->].
pose proof(Apart _ _ _ _ Own Seg)as Sep;unfold segment_apart in *;tauto.
- pose proof R as(top & _ & _ & _ & P & _ & _ & _ & Tx & Fence & Msg & First & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros b len a _ _ Top Sep Cell.
specialize(Sep base size(conj eq_refl eq_refl)).
unfold contained_word in Cell;unfold segment_apart in Sep;apply W;lia.
Qed.

Lemma clear_key_peer {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key spec row:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
List.In spec tx_rows ->spec<>account_row ->
gas_cell s tx(record_offset spec)=Word(table_address row) ->reusable_instance_ready s hp row ->
(forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
apart_from(fun c k=>c=b /\k=len)row ->contained_word b len a ->memory t a=memory s a) ->
clear_account_key s tx key ->clear_account_key t tx key.
Proof.
intros R H N Grow D B I Ne Slot Ready W.
refine(clear_key_segments s t bs pl rows n bo arr tx log builder msg fence first hp stop key
(instance_segments row) R H N Grow D B _ _ _).
- intros r Field Live _;exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec account_row row r R H I ltac:(right;left;reflexivity) Ne Slot Ready Field Live).
- destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec _ R I Slot)as(top & actual & _ & _ & Id & _ & A & Apart).
assert(Eq:actual=row)by exact(reusable_address_unique s top hp actual row A Ready Id);subst actual.
pose proof R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
destruct(Bounds _ _ Own)as(Lo & _ & Hi).
unfold gas_cell;refine(W tx 72 _ Lo ltac:(lia) Hi _ _).
+ intros b l c k [-> ->] Seg;exact(Apart _ _ _ _ Own Seg).
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros b l a Lo Len Top Sep Cell;refine(W b l a Lo Len Top _ Cell).
intros x n0 c k [-> ->] Seg;exact(Sep c k Seg).
Qed.
End QcEO.

Module QdzL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY QT QMw QaE QQ Qab QJ Qag QcEO QXW Qh4 QaCa QiX QaH Quo QML QN QaJ Qad QaR.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem credit_delete_key {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret addr:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
clear_account_key s tx addr ->clear_account_key t tx addr.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Seed.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete_frame_named clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & _ & _ & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(clear_key_data s t tx addr Early D B Seed).
- unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.

assert(Inside:clear_account_key inside tx addr).
{ refine(clear_key_owned s inside bs pl rows n bo arr tx log builder msg fence first h stop addr log journal_bytes
Layout Ptr Stop (proj1 Span) Domain Byte _ After _ Seed).
- left;left;right;right;right;left;right;split;reflexivity.
- intros a Low Away;exact(Writes a (or_introl Low) ltac:(lia)). }
apply(clear_key_data last t tx addr (f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)).
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as C.
assert(Hlast:heap_ptr_at last next).
{ unfold heap_ptr_at;rewrite(delete_global_read inside last (strlit "heap_ptr") v
ltac:(right;right;left;reflexivity) C Eval);exact Next. }
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
refine(clear_key_peer inside last bs pl rows n bo arr tx log builder msg fence first next next addr storage_outer_row row
Live Next Hlast (N.le_refl _) D B ltac:(right;right;right;left;reflexivity)
ltac:(discriminate) AtField Ready _ Inside).
intros b len a Low Len Top ApartCell WordCell.
exact(runtime_delete_writes inside last row next v Ready C Table Eval a
(apart_cell row b len a ApartCell WordCell)).
Qed.
End QdzL.

Module QdzM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qanh QQ Qab QJ QcEO QXW Qcg Qkq QaH QML QN Qar QaJ Qad QaR.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem credit_mark_key {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret addr:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
clear_account_key s tx addr ->clear_account_key t tx addr.
Proof.
intros Map Layout Visit Run Seed.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.

destruct(returning_marked_heap_floor table_set s t (w2n h) ret (proj1(path_mapped _ _ _ _ Map Visit))
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
(ex_intro _ h (conj Ptr (conj (N.le_refl _) Hi))) Run)as(stop & Next & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(clear_key_peer s t bs pl rows n bo arr tx log builder msg fence first h stop addr storage_mark_row row
Layout Ptr Next Grow D B ltac:(right;right;left;reflexivity)
ltac:(discriminate) Field Ready _ Seed).
intros b len a Low Len Top Sep Cell.
exact(reusable_set_segment s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run b len a Low Len Top
((proj1(apart_as_segments _ _))Sep _ _ (conj eq_refl eq_refl)) Cell).
Qed.
End QdzM.

Module QYC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfB Qbp Qas QY QT Qah QMw QaJP QcDX Qay QcP QbbN QaE QQ Qa7 QcM QeJ Qab QeL QOF Qaf Qan QasV QJ QhW Qac Qag QcEO QdzL QXW QHd QdzM QaH QN Qaz QaSP Qbv Qad Qgy Qao QyN QaR Qw7.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).

Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](QcM.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Theorem credit_clear_key {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret addr:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n(block_key_address bs)+64<=w2n bo ->w2n log+journal_bytes<=w2n bo ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
clear_account_key en tx addr ->clear_account_key t tx addr.
Proof.
intros R Map Ready Reads Floor Links Order Sk Before After Log Cap Buffer Below Run0 Seed.
set(buf:=block_key_address bs)in *.
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run0)
as[Early|(caller & z0 & last & value & At & Seen0 & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run0)as(D & _ & B & _);exact(clear_key_data en t tx addr Early D B Seed).
- assert(Key:forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord buf)).
{ intros z Rz;destruct clear_record_checks as(_ & _ & ClosedSk & RootSk).
exact(eq_trans(proj2(reached_keeps_key _ _ ClosedSk _ _ _ _ (proj1 Map)RootSk Rz))Sk). }
set(P:=fun z:state 64 F=>clear_account_key z tx addr).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v)
by(intros u v;exact(clear_key_data u v tx addr)).
destruct clear_prefix_checked as(Closed & Check).
assert(Prefix:P caller).
{ refine(framed_reached_prefix clear_storage en P Same Map delete_site in_clear clear_prefix_leaf clear_prefix_call
clear_storage en storage_clear_delete_call caller _ _ Closed Check (reached_root _ _) Seed At eq_refl).
- intros p Good u out v Seen Live Run _;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);refine(Same u v _ D B Live).
exact(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good u v out
(path_code _ _ (proj1 Map) _ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(path_code _ _ (proj1 Map) _ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in *.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof Call as(vs & Args & Lookup & Tick).
destruct clear_prefix_decls as(SetDecl & KeyDecl & SetQuiet & KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+ rewrite Code in Lookup;refine(Same u v _ D B Live).
exact(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup z v out Code Run).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(rv & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
pose proof(proj1(indexed_storage_clear_reached_call en u p (strlit "htab_set") args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
assert(Rz:R z)by exact(runtime_message_tables_same_data u z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
exact(credit_mark_key en z v bs pl rows n bo arr tx log builder msg fence first rv addr Map Rz AtBody Run (Same u z eq_refl eq_refl eq_refl Live)).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(rv & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(storage_key_range z v buf rv Code (Key z AtBody)
ltac:(pose proof(w2n_lt bo);lia)Run)as(Names & Words).
pose proof(proj1(indexed_storage_clear_reached_call en u p (strlit "sk_make") args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
pose proof Tables as(hp & old & fresh & warm & Ptr & _).
assert(Next:heap_ptr_at v hp)by(unfold heap_ptr_at;rewrite Names;exact Ptr).
refine(clear_key_owned u v bs pl rows n bo arr tx log builder msg fence first hp hp addr buf 64
Tables Ptr Next (N.le_refl _) D B _ (proj2 Order) _ Live).
* left;apply active_key_region.
* intros a _ Bounds;apply Words;lia. }
destruct(indexed_storage_clear_reached_call en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links At
ltac:(split;reflexivity) eq_refl)as(Tables & _ & _ & _ & Whole & _).
assert(TablesZ:R z0)by exact(runtime_message_tables_same_data caller z0 bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry) Tables).
assert(Outer:gas_cell z0 tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z0)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z0 clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen0)as Binding.
assert(J:FLOOKUP(globals z0)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z0)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
apply(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)).
exact(credit_delete_key en z0 last bs pl rows n bo arr tx log builder msg fence first value addr
Map TablesZ Ts Outer Before After J C Seen0 Eval
(Same caller z0 (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry) Prefix)).
Qed.

Lemma credit_commit_from_inputs {F}(entry:state 64 F) bo saved:
mapped entry ->(exists bs tx key,credit_index_inputs entry bs tx key) ->
credit_commit_seed entry bo saved.
Proof.
intros M (bs & tx & key & Inputs).
exists bs,tx,key;split;[exact Inputs|].
intros u v value Visit Eval Live
(base & pl & rows & n & arr & other & log & buf & msg & fence & first & Tables & Before & After & Gap & J & Cap & Order & Key & Buffer)
Bg Tg (Ix & Floor & Links & Resident).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bg in Bs;injection Bs as <-;rewrite Tg in Ts;injection Ts as <-.
exact(credit_clear_key u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value key
(path_mapped _ _ _ _ M Visit) Tables Ix Floor Links Order Key Before After J Cap Buffer Gap Eval Resident).
Qed.
End QYC.

Module QYU.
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
Import alignment.
Import QasH QaAJ Qbp QaA Q0v QU Ql7 QQ Qab QJ Qac Qeu QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma account_update_with_address {F} root (start b fin:state 64 F) hp rv key:
has_word b(strlit "addr")key ->mapped start ->reached root start after_account_lookup b ->heap_ptr_at b hp ->w2n hp<=w2n heap_limit ->
evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin) ->
exists mid post,reached root start commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),post) /\state_frame fin=state_frame post /\clock fin=clock post /\
fresh_allocation_frame b mid hp(heap_next hp(n2w 56)) /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\
memaddrs mid=memaddrs b /\be mid=be b /\has_word mid(strlit "addr")key.
Proof.
intros Addr M Next H Hi Rest.
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached root start after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ M AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached root start commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:fresh_allocation_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
exists mid,post;split;[exact AtMid|split;[exact After|split;[exact Finish|split;[exact Cpost|split;[exact Fm|split;[exact Range|]]]]]].
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|].
split;[rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu|].
assert(AddrU:has_word u(strlit "addr")key).
{ unfold has_word;rewrite(frame_slot_sound(strlit "addr")account_copy_call eq_refl _ _ _ Copy I);exact Addr. }
unfold has_word;rewrite(frame_slot_sound(strlit "addr")(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))eq_refl _ _ _ StoreRun I).
unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact AddrU.
Qed.
End QYU.

Module QYV.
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
Import QbP QUH QLY Qdc QSi QT QU Qav Qap Qak Qv8 Qdh QQ QcZ Qcy Qab Qai QIu QJ Qg6 Qeu Qpq Qaa QaH QaQ QN Qmw QG QE2 QsX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem payment_lookup_frozen input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->runtime_tables_owning en bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
has_word en(strlit "addr")target ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
runtime_tables_owning z bs tx msg fence first owns /\ frozen owns bs en z.
Proof.
intros D start Root U P Time Sponge Seed BsR TxR MsgR P88 RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root (function_body guestFn_get_account)en)as Visit.
destruct(reached_optional_return_high input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite get_account_shape in Visit,Run,Root.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qcy.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
destruct(resident_layout input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Root ReadSite) U P Get0 ltac:(lia) Sponge target
(table_resident_key_frame en e _ _ _ _ eq_refl Tk)
(table_resident_key_frame en e _ _ _ _ eq_refl Bk) K
(runtime_msg_state_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) owns (runtime_tables_frame en e bs tx msg fence first owns eq_refl Seed) BsR TxR MsgR P88)as(Ry & Slot & Frozen).
pose proof Ry as(hp & old & fresh & warm & L).
pose proof L as(Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(empty_fresh start en y (set_var(strlit "a")result(set_locals(locals en)y)) last z _ hp ret
M0 (Qav.declaration_base _ _ _ D) Root Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
split.
2:{ intros a Tr;rewrite(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Sponge(proj1 Tr))
(tracked_below y bs tx msg fence first owns hp a Slot Ptr Tr)).
exact(Frozen a Tr). }
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(layout_reservations y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L
(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G (strlit "bs") ltac:(discriminate))(G (strlit "ts") ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_ owns Slot).
intros a Cell.
exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Sponge
(lookup_layout_above_block y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End QYV.

Module QdzN.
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
Import Qaw QbP QUH QLY QaHj QY QT QU Qav Qap QZ Qak QGF Qv8 Qdh QQ QcZ Qcy Qab Qai QIu QJ Qg6 Qeu Qpq Qaa QaH QFu QN Qam Qmw QG QaJ Qad QsX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma output_extent (s:S) bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp -> w2n bs<=w2n bo ->
contained_word bo 72 (bo+n2w 32)%w /\ w2n bs<=w2n(bo+n2w 32)%w /\ w2n(bo+n2w 32)%w+8<=w2n hp.
Proof.
intros R H Gap.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct R as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(proj2(proj2(Bounds bo 72 Own)))as Fit.
assert(Pos:w2n(bo+n2w 32)%w=w2n bo+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
unfold contained_word;lia.
Qed.

Theorem resident_receipt_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs<=w2n bo ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\ gas_cell t bo 32=gas_cell s bo 32.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Gap.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:owns bo 72)by(left;left;right;right;right;left;left;right;left;auto).
pose proof RM as(h & _ & _ & _ & Ptr & _).
pose proof(proj1(output_extent s _ _ _ _ _ _ _ _ _ _ _ _ h RM Ptr Gap))as Cell.
refine(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (fun st=>gas_cell st bo 32=gas_cell s bo 32) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run eq_refl).
- intros x y R E I;exact(eq_trans(f_equal(fun st:S=>gas_cell st bo 32) E)I).
- intros x y addr R T Mx _ A Mark I.
exact(eq_trans(owning_transaction_read_mark_owned x y bs tx msg fence first owns (Build_record_table 8 20 24 32) "addr" addr R (or_introl eq_refl) Mx A Mark bo 72 _ Own Cell)I).
- intros x y addr v R T Mx _ _ Mark I.
exact(eq_trans(owning_block_read_mark_owned x y bs tx msg fence first owns v R Mx Mark bo 72 _ Own Cell)I).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia) Rm Sponge Nib Before Read)|].
pose proof(output_extent x _ _ _ _ _ _ _ _ _ _ _ _ hp Rm H Gap)as(_ & Lo & HiWord).
exact(eq_trans(Keep (bo+n2w 32)%w ltac:(lia) ltac:(lia))I).
Qed.

Theorem resident_receipt_lookup input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
has_word en(strlit "addr")target ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first /\ gas_cell z bo 32=gas_cell en bo 32.
Proof.
intros D start Root U P Time Sponge Gap RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root (function_body guestFn_get_account)en)as Visit.
destruct(reached_optional_return_high input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite get_account_shape in Visit,Run,Root.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qcy.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
destruct(resident_receipt_optional input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Root ReadSite) U P Get0 ltac:(lia) Sponge target
(table_resident_key_frame en e _ _ _ _ eq_refl Tk)
(table_resident_key_frame en e _ _ _ _ eq_refl Bk) K
(runtime_msg_state_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Gap)as(Ry & Slot).
pose proof Ry as(hp & old & fresh & warm & L).
pose proof L as(Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(empty_fresh start en y (set_var(strlit "a")result(set_locals(locals en)y)) last z _ hp ret
M0 (Qav.declaration_base _ _ _ D) Root Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
split.
2:{ pose proof(output_extent y _ _ _ _ _ _ _ _ _ _ _ _ hp Ry Ptr Gap)as(_ & Lo & HiWord).
exact(eq_trans(fresh_low _ _ _ _ Out (bo+n2w 32)%w ltac:(lia) ltac:(lia))Slot). }
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(runtime_lookup_layout_frame y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L
(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G (strlit "bs") ltac:(discriminate))(G (strlit "ts") ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Sponge
(lookup_layout_above_block y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End QdzN.

Module QYq.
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
Import alignment.
Import Qas QY QT QU Qap QJn Qai Qaf QJ QhW Qac Qag Q06 QHB QHC QHd QWF Q7a Qtg QdzN QN QG Qgy QyN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import SourceSemantics Parameters.
Local Abbreviation lookup_body:=(function_body guestFn_get_account).

Definition credit_site_ready {F}(s:state 64 F) key:=settlement_read s key /\credit_clear_fields s.

Lemma credit_site_frame {F}(u s:state 64 F)key:
state_frame s=state_frame u ->credit_site_ready u key ->credit_site_ready s key.
Proof.
intros Frame ((bs & tx & B & T & Ix & Mode) & Fields).
assert(G:globals s=globals u)by exact(f_equal (@globals 64 F) Frame).
split.
- exists bs,tx;rewrite G;refine(conj B(conj T(conj (read_indexes_state_frame u s bs tx Frame Ix) _))).
destruct Mode as[Low|(m & f & a & Al & owns & R & Own)];[now left|right].
exists m,f,a;split;[exact Al|exists owns;exact(conj(owning_state_frame u s bs tx m f a owns Frame R) Own)].
- intros b x Bg Tg;rewrite G in Bg,Tg.
destruct(Fields b x Bg Tg)as(I & L & Rows).
split;[exact(read_indexes_state_frame u s b x Frame I)|split].
+ apply(transaction_field_floor_frame u s x L);intros;unfold gas_cell;rewrite(f_equal (@memory 64 F) Frame:memory s=memory u);reflexivity.
+ intros spec InRow;exact(linked_transaction_field_data u s x spec (f_equal (@memory_globals F) Frame)
(f_equal (@memaddrs 64 F) Frame)(f_equal (@be 64 F) Frame)(Rows spec InRow)).
Qed.

Theorem credit_site_lookup input ctxt s0 k lower bo word s t rv addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start lookup_body s ->
evaluate(lookup_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
joint_credit bo word s ->has_word s(strlit "addr")addr ->credit_site_ready s addr ->
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n sponge_frontier<=w2n bs /\w2n bs<=w2n bo) ->
joint_credit bo word t /\after_credit_lookup t addr.
Proof.
intros D start U P Root Run Time (Group & Slot) Addr (Read & Fields) Bounds.
pose proof Group as(bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & Journal & Tables).
pose proof(journal_return s t lookup_body _ log (path_code QG.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Root) eq_refl Run Journal)as Kept.
pose proof Tables as(hp & old & fresh & warm & Ptr & A & Cap & Pos & X & Y & Z & Top & Bs & Ts & _).
destruct(Bounds bs Bs)as(Front & Gap).
destruct(settlement_read_resident s bo addr bs tx Group Read Bs Ts)as(Tk & Bk).
assert(Seed:credit_lookup_inputs s bs tx addr).
{ refine(conj Bs(conj Ts(conj Addr(conj Fields _)))).
destruct Read as(b & x & B & T & _ & Mode).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
destruct Mode as[Low|Reg];[left;lia|now right]. }
destruct(indexed_credit_lookup input ctxt s0 k s t rv lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first addr
D Root U P Time Front (credit_lookup_seed s bo bs tx addr Group Seed) Tables Tk Bk Addr Run)as(End & After).
split.
- split;[exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj Kept End)|].
exact(eq_trans(proj2(resident_receipt_lookup input ctxt s0 k s t rv lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first addr
D Root U P Time Front Gap Tables Tk Bk Addr Run))Slot).
- destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
exists bs,tx;exact(conj B(conj T After)).
Qed.
End QYq.

Module QXi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbP3 Qbu QaV QdR QJ Qag QJX QW3 Qa5 QN Qa9 QvU Qi4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.

Definition sender_credit:=ether_call[sender_operand;credit_amount "gra"].
Definition fee_credit:=ether_call[fee_operand;credit_amount "tf"].

Fixpoint pair_after_bindings(p:prog 64):option(prog 64*prog 64):=
match p with
|Dec _ _ _ q=>pair_after_bindings q
|DecCall _ _ f _ q=>if credit_reader f then pair_after_bindings q else None
|Seq a(Seq b rest)=>match collect_sites ether_mark rest with nil=>Some(a,b)|_=>None end
|_=>None end.

Local Example receipt_pair:
pair_after_bindings message_continuation=Some(sender_credit,fee_credit).
Proof. vm_compute;reflexivity. Qed.
End QXi.

Module QYW.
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
Import alignment.
Import Qkj QY QT QU QaG Quk QcZ QJ Qac Qag QJX Q06 QFd QXi QaR0 QYq Qtg QLy Qbx Qa5 QN Qa9 Qao Qi4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import SourceSemantics Parameters.
Import HostMemory.
Lemma credit_address_ready {F}(s:state 64 F)bo key:
settlement_group s bo ->credit_clear_fields s ->credit_address s key ->credit_site_ready s key.
Proof.
intros (bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & _ &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _) Fields Addr.
split;[|exact Fields].
exists bs,tx;exact(conj B(conj T(conj(proj1(Fields bs tx B T))(Addr bs tx B T)))).
Qed.













Import QQy.
End QYW.

Module QdzO.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qas QY QT Qzs QU QQ Qab QJ Qag QYC QXW QHd QG0 QWF QXw QQy Qtg QEM Qhu QN QaJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation js := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
End QdzO.

Module QdzP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qaw QSh Qdc QP8 Qas QY QT QAf Qzs QU QaE QQ QRU Qab Qbd QJ QhW Qac QbK QG0 QWF QXw QQy Qtg QfU Qhu Qhq QT6 QaH QML QN Qam Qar QtX Qaz QaJ Qad QaR Qb0.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Opaque evaluate guest_table guestAst.
End QdzP.

Module QYD.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QY QT QU QQ Qab QJ QHd QG0 QWF QXw QdzO QQy QdzP Qaa QN QaJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation js := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).




Local Abbreviation credit_body:=(function_body guestFn_create_ether).
End QYD.

Module QdzQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qaw QSh QxX Qdc QY QT QMw Qanh QaE Qfw QQ QgW Qa2 QRU Qab Qbd QJ QhW Qac QbK Qhu QbdD Qkq QaCa QaH QaQ QML Qam Qar QaJ Qad Qgy Qbe QyN QaR Qb0 Qae.
Open Scope N_scope.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
End QdzQ.

Module QdzR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbp QaN4 QxX QY QT Qah QMw QaJP QcDX Qay QcP QaE QQ Qa7 QcM QeJ QeL QOF Qaf Qan QasV QJ QhW Qac Qag QdzQ QaH QaQ QN Qam Qaz QaSP Qbv QE2 Qgy Qao QyN QaR Qw7.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).

Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](QcM.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.
End QdzR.

Module QYX.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qaw Qas QT QQ Qab QYD QQy QdzR Qtg QfU Qhu QaH QN Qam Qaz QaJ.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
End QYX.

Module QbYk.
 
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
Import Qk6 Qaw QR4 Qdc QSi QT QU Qap Qja QcZ Qye Qai QJ Qg6 QaHo Qpq Qaa Qbi QaH QaQ QN QG Qbk QsX.
Import QdJ Qxw.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem history_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
forall X,runtime_tables_owning s bs tx msg fence first X ->frozen X (low_spot start) s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O (low_spot start) s t).
{ destruct Query as[Separated|(TxKey & BlockKey)].
- assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2(proj2 Ix)) L)as(Tx & Bl).
exact(proj2(proj2(tri_account_tables_k (low_spot start) input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _) RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O (low_spot start) s t).
{ refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning u bs tx msg fence first O /\frozen O (low_spot start) s u)
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl))) _ _ _ _ Run).
- intros u v E (R & A & Fz);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(preserve_reservations_frame u v bs tx msg fence first E O A)(frozen_frame O (low_spot start) s u v E Fz)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (R & A & Fz) Fr;split.
+ exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ split;[exact(owning_heap_frame u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u (low_spot start) bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad (R & A & Fz) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key (table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) R O A BsR TxR MsgR P88)
as(Post & Own & Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a (Lo & b & len & R & C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R) C)].
Qed.
End QbYk.

Module QYc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import panSem panProps.
Import alist.
Import Base Classical.
Import words.
Import extra.
Import option.
Import alignment.
Import asm.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import HostMemory.
Import Classical.
Import panProps.
Import Qaw QSh Qdc QP8 Qas QY QT QAf Qzs QU QaE QQ QRU Qab Qbd QJ QhW Qac QbK QG0 QWF QXw QQy Qtg QfU Qhu Qhq QT6 QaH QML QN Qam Qar QtX Qaz QaJ Qad QaR Qb0 Qag QYC QXW QHd QEM QbP QaA Qik QcZ QpZ Qaf QYU QHC Qeu Qbx Qbk Qao QsX Qae QUH QLY QSi Qav Qap Qak Qv8 Qdh Qcy Qai QIu Qg6 Qpq Qaa QaQ Qmw QG QE2 QHB QYV QYq Qkj QJX QYW QXi Qa5 Qa9 Qi4 QYD QYX ReceiptHistoryRelocationStep QWj ReceiptHistoryCoveredDestroy Qa7 QOZ.
Import QFJ.
Import QPs.
Import Qk6.
Import Qbi.
Import Qye.
Import QOF.
Import QZ.

Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation commit_body := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation credit_body := (function_body guestFn_create_ether).
Local Abbreviation lookup_body := (function_body guestFn_get_account).
Local Definition account_row:=Build_record_table 16 20 24 32.

 
Definition kept_word (start:S)(log bs b p:word 64):=
(w2n log+journal_bytes<=w2n b /\w2n(block_key_address bs)+64<=w2n b) \/
(w2n p+8<=w2n bs /\Qxw.low_spot start p).
Definition kept_step (start:S)(log:word 64)(s t:S)bs tx msg fence first:=
forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X /\
forall b len p,X b len ->contained_word b len p ->kept_word start log bs b p ->memory t p=memory s p.

Lemma kept_trans start log (s x t:S)bs tx msg fence first:
kept_step start log s x bs tx msg fence first ->kept_step start log x t bs tx msg fence first ->
kept_step start log s t bs tx msg fence first.
Proof.
intros A B X R;destruct(A X R)as(Rx & Ka);destruct(B X Rx)as(Rt & Kb).
split;[exact Rt|intros b len p I W K;exact(eq_trans(Kb b len p I W K)(Ka b len p I W K))].
Qed.

Lemma kept_data start log (s t:S)bs tx msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->kept_step start log s t bs tx msg fence first.
Proof.
intros D A B X R;split;[exact(owning_data_same s t bs tx msg fence first X R D A B)|].
now rewrite(f_equal fst D:memory t=memory s).
Qed.

Lemma kept_both start log (s t:S)bs tx msg fence first:
history_relocation_step log s t bs tx msg fence first ->
Qba7.history_relocation_step log s t bs tx msg fence first ->
kept_step start log s t bs tx msg fence first.
Proof.
intros A B X R;destruct(A X R)as(Rt & Hi);destruct(B X R)as(_ & Lo).
split;[exact Rt|intros b len p I W [K|(K & _)]].
- exact(Hi b len I K p W).
- exact(Lo b len I Logic.I p (conj W K)).
Qed.

 
Theorem kept_jset (start en s t:S) bs pl rows n bo arr tx log builder msg fence first ret key:
mapped en ->reached commit en jset s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
bound_credit_index s bs tx key ->has_word s(strlit "key")key ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
kept_step start log s t bs tx msg fence first.
Proof.
intros Map Visit Tables (Bg & Tg & Reads & Floor & Links & h0 & r0 & H0 & Old & OldRow & Resident) K0 Before After Log Cap Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & arg & value & _ & Field & T & K & V).
unfold has_word in K0,K;rewrite K0 in K;injection K as <-.
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K0 V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
set(R:=fun st:S=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
account_row tab Tables Member Field)as(h & row & H & _ & Address & _ & Ready & Apart).
unfold heap_ptr_at in H,Ptr,H0;rewrite Ptr in H,H0;injection H as <-;injection H0 as <-;subst tab.
rewrite Field in Old;injection Old as Same.
assert(Chosen:r0=row)by exact(reusable_address_unique s hp hp r0 row(proj1 OldRow)Ready (eq_sym Same)).
subst r0.
assert(Carry:reusable_instance_ready z stop row).
{ refine(journal_prefix_reusable_row s z hp stop log row Ready _ (proj1 Span) Domain Byte Write).
intros x len b n0 [-> ->] Seg;exact(Apart _ _ _ _ Own Seg). }
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
unfold heap_ptr_at in Stop,H;rewrite Stop in H;injection H as <-.
rewrite Slot in Current;injection Current as Adr.
assert(Eq:current=row)by exact(reusable_address_unique z stop stop current row (proj1 Linked)Carry(eq_sym Adr)).
subst current;exact Linked. }
pose proof(widen_resident_read_key hp stop row key Resident (proj1 Span))as Query.
assert(Q:resident_tx_key z (table_address row) key)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
assert(Step:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X /\
forall b len p,X b len ->contained_word b len p ->kept_word start log bs b p ->memory t p=memory s p).
{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X Tables RX)as Group.
assert(GroupZ:runtime_tables_owning z bs tx msg fence first O).
{ refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ O Group)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(resident_tx_tables z last bs tx msg fence first account_row (table_address row) key value rv
O BsR TxR MsgR MapZ GroupZ Member Q Slot Tab Key Value Eval)as(Post & Keep & _).
split;[exact(runtime_tables_frame last t bs tx msg fence first X End
(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post))|].
intros b len p I W Zone.
rewrite(f_equal (fun u:S=>memory u p)End:memory t p=memory last p),(Keep b len p (or_intror I) W).
pose proof RX as(h1 & _ & _ & _ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H1;rewrite Ptr in H1;injection H1 as <-;destruct(Bounds b len I)as(_ & _ & Fit).
apply Write;[left;unfold contained_word in W;lia|].
unfold contained_word in W;destruct Zone as[(Hi & _)|(Lo & _)];lia. }
split;[exact(proj1(Step _ Tables))|exact Step].
Qed.

Lemma low_lookup input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key (O:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start lookup_body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(lookup_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n sponge_frontier<=w2n bs ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first O ->
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(n2w 88)(w2n bs+80-88) ->
Qxw.frozen O (Qxw.low_spot start) s t.
Proof.
intros D start Visit U P Run Time Sponge TxKey BlockKey Ka RM Tables BsR TxR MsgR P88.
set(low:=Qxw.low_spot start).
set(Q:=fun u:S=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning u bs tx msg fence first O /\Qxw.frozen O low s u).
enough(Pair:Q t)by exact(proj2(proj2 Pair)).
refine(returning_account_frame_k input ctxt initial k lookup_body s s t ret Q
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl))) _ _ _ _ Run).
- intros u v E (R & A & Fz);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(runtime_tables_frame u v bs tx msg fence first O E A)(Qxw.frozen_frame O low s u v E Fz)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & X & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (R & A & Fz) Fr;split.
+ exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ split;[exact(owning_heap_frame u v _ _ _ _ _ _ hp next A Fr)|].
intros a W;rewrite(table_older_words _ _ _ _ Fr a(Qxw.tracked_below u low bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)W));exact(Fz a W).
- intros en last v At Fr Ad (R & A & Fz) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(Qxw.resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key (table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) R O A BsR TxR MsgR P88)
as(Post & Own & Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))).
Qed.

Theorem kept_lookup input ctxt s0 k lower bo s t rv addr bs pl rows n arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start lookup_body s ->
evaluate(lookup_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
has_word s(strlit "addr")addr ->credit_site_ready s addr ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
kept_step start log s t bs tx msg fence first.
Proof.
intros D start U P Root Run Time Addr (Read & _) Sponge Before J RM.
set(base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Group:settlement_group s bo)by(exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;auto).
destruct(settlement_read_resident s bo addr bs tx Group Read Bs Ts)as(Tk & Bk).
assert(Step:kept_step start log s t bs tx msg fence first).
{ intros X RX;set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(payment_lookup_frozen input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr O
D Root U P Time Sponge Tables BsR TxR MsgR P88 RM Tk Bk Addr Run)as(Final & Hi).
pose proof(low_lookup input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr O
D Root U P Run Time Sponge Tk Bk Addr RM Tables BsR TxR MsgR P88)as Lo.
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I) Final)|].
intros b len p I W [(High & _)|(_ & Low)].
- apply Hi;split;[unfold contained_word in W;lia|exists b,len;exact(conj(or_intror I)W)].
- apply Lo;split;[exact Low|exists b,len;exact(conj(or_intror I)W)]. }
exact(conj(proj1(Step base RM))Step).
Qed.

 
Theorem kept_commit (start entry t:S) bo saved key bs pl rows n arr tx log buf msg fence first ret:
mapped entry ->has_word entry(strlit "addr")key ->
joint_credit bo saved entry ->
(exists b x k,credit_index_inputs entry b x k) ->
(forall p s w,reached commit entry p s ->joint_credit bo w s ->credit_clear_journal s bo) ->
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
runtime_message_tables entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
evaluate(commit,entry)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
kept_step start log entry t bs tx msg fence first.
Proof.
intros M Addr Joint Inputs Sites Journal Tables Run.
destruct(credit_commit_from_inputs entry bo saved M Inputs)as(b0 & x0 & k & (Bg & Tg & Named & Index) & Clear).
unfold has_word in Named,Addr;rewrite Addr in Named;injection Named as <-.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bg in Bs0;injection Bs0 as ->;rewrite Tg in Ts0;injection Ts0 as ->.
set(R:=fun z:S=>runtime_message_tables z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
set(P:=fun z:S=>joint_credit bo saved z /\bound_credit_index z bs tx key /\
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) /\R z /\kept_step start log entry z bs tx msg fence first).
assert(Same:forall s z,memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Data Dom Byte ((Group & Slot) & Rows & J & Rs & Step).
refine(conj (conj (settlement_group_same s z bo Data Dom Byte Group) _)
(conj (bound_credit_data s z bs tx key Data Dom Byte Rows)(conj _(conj
(runtime_message_tables_same_data s z bs pl rows n bo arr tx log _ msg fence first Data Dom Byte Rs)
(kept_trans start log entry s z _ _ _ _ _ Step (kept_data start log s z _ _ _ _ _ Data Dom Byte)))))).
- unfold gas_cell;rewrite(f_equal fst Data:memory z=memory s);exact Slot.
- rewrite(f_equal snd Data:globals z=globals s);exact J. }
enough(Done:P t)by(destruct Done as(_ & _ & _ & A & B);exact(conj A B)).
refine(observed_commit_return entry t P ret M Run _ (fun s z _=>Same s z) _
(conj Joint(conj (conj Bg(conj Tg Index))(conj Journal(conj Tables (kept_data start log entry entry _ _ _ _ _ eq_refl eq_refl eq_refl)))))).
- intros s z E;exact(Same s z (f_equal (@memory_globals _) E)(f_equal (@memaddrs 64 _) E)(f_equal (@be 64 _) E)).
- intros b u v value Kind Visit Eval (Current & (B & X & I) & J & Ru & Step).
pose proof(Sites b u saved Visit Current)as Pack.
pose proof Pack as(b1 & p1 & r1 & n1 & a1 & x1 & l1 & f1 & m1 & e1 & g1 & T1 & Before & After & _ & J1 & Cap & Order & KeyG & _).
pose proof T1 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B1 & X1 & _).
rewrite B in B1;injection B1 as <-;rewrite X in X1;injection X1 as <-;rewrite J in J1;injection J1 as <-.
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct Kind as[->| ->].
+ pose proof(modify_state_commit_journal_key entry u key (proj1 M) Addr Visit)as K.
destruct(credit_index_set entry u v bo saved value key bs tx M Visit Pack B X K I Eval Current)as(Jv & Bv).
destruct(kept_jset start entry u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value key
M Visit Ru (conj B(conj X I)) K Before After J Cap Eval)as(Rv & Next).
exact(conj Jv(conj Bv(conj(journal_return u v jset _ log (proj1 Mu) eq_refl Eval J)(conj Rv
(kept_trans start log entry u v _ _ _ _ _ Step Next))))).
+ destruct(credit_index_clear u v bo saved value key bs tx Mu Pack B X I Eval Current
(Clear u v value Visit Eval Current Pack B X I))as(Jv & Bv).
destruct I as(Reads & Floor & Links & _).
pose proof(kept_both start log u v bs tx msg fence first
(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value
Mu Ru Reads Floor Links Order KeyG Before After J Cap Eval))
(proj2(QbYi.history_covered_destroy_storage u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value
Mu Ru Reads Floor Links Order KeyG Before After J Cap Eval)))as Next.
exact(conj Jv(conj Bv(conj(journal_return u v clear_storage _ log (proj1 Mu) eq_refl Eval J)(conj (proj1(Next _ Ru))
(kept_trans start log entry u v _ _ _ _ _ Step Next))))).
Qed.

Theorem kept_credit input ctxt s0 k lower bo word s t rv target bs pl rows n arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start credit_body s ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
has_word s(strlit "addr")target ->credit_site_ready s target ->joint_credit bo word s ->
(forall p u w,reached credit_body s p u ->joint_credit bo w u ->credit_clear_journal u bo) ->
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n log ->w2n bs<=w2n bo ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
kept_step start log s t bs tx msg fence first.
Proof.
intros D0 start U P Root Run Cut Target Ready Joint Sites Order Below Journal0 Tables0.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D0)(declaration_domain guestAst _ s0 D0)).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof(reached_root credit_body s)as Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
rewrite(proj1 Ms) in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L)as(addr & -> & Addr & _).
assert(Key:has_word s(strlit "addr")addr).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some[ValWord addr])in A.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)(strlit "addr"))eqn:K;[injection A as ->;exact K|discriminate A]. }
unfold has_word in Target,Key;rewrite Key in Target;injection Target as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Look)as Tl.
set(q:=set_locals ls(dec_clock s))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Enter)as RootQ.
pose proof(joint_credit_frame bo word s q eq_refl Joint)as Jq.
pose proof(credit_site_frame s q addr eq_refl Ready)as Rq.
pose proof(runtime_tables_frame s q bs tx msg fence first _ eq_refl Tables0)as Tq.
destruct(kept_lookup input ctxt s0 k lower bo q z ret addr bs pl rows n arr tx log buf msg fence first
D0 U P RootQ Look ltac:(lia) Addr Rq (proj1 Order) (proj2 Order) Journal0 Tq)as(TablesZ & StepZ).
destruct(credit_site_lookup input ctxt s0 k lower bo word q z ret addr D0 U P RootQ Look ltac:(lia) Jq Addr Rq
ltac:(intros b B;pose proof Tq as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _);change(globals q)with(globals s)in B;change(globals q)with(globals s)in Bs;
rewrite Bs in B;injection B as <-;exact(conj (proj1 Order) Below)))as(JointZ & Fields).
pose proof(proj1 JointZ)as Group.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof TablesZ as(hp & old & fresh & warm & H & _ & Hi & _).
assert(AddrB:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(account_update_with_address _ s b fin hp rv addr AddrB Ms Next H Hi Rest)as(mid & post & At & After & Finish & _ & (G & W) & Range & Dom & Byte & AddrMid).
assert(Hp:heap_ptr_at mid(heap_next hp(n2w 56)))by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0))) mid post rv eq_refl After)as(u & Invoke & Ret).
destruct(returning_local_call mid u None(strlit "modify_state_commit")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached credit_body s (Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached credit_body s body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & Args & D & _).
assert(Fn2:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body mid _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Ms) _ _ At) Fn2 D)as ->.
assert(Bound:has_word (set_locals ps(dec_clock mid))(strlit "addr")addr).
{ unfold args in Args;cbn[extra.OPT_MMAP eval] in Args.
unfold has_word in AddrMid;rewrite AddrMid in Args.
destruct(FLOOKUP(locals mid)(strlit "a"))as[value|];[|discriminate Args];injection Args as <-.
unfold lookup_code in D;rewrite (path_code _ _ (proj1 Ms) _ _ At),Fn2 in D.
destruct(_ && _)%bool in D;[injection D as Eps Er;subst ps sh;reflexivity|discriminate D]. }
assert(Copy:table_heap_frame z (set_locals ps(dec_clock mid)) hp(heap_next hp(n2w 56))).
{ constructor;[exact H|exact Hp| | | | |exact Dom|exact Byte|exact W].
- unfold heap_next;apply aligned_align.
- lia.
- change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals b)(strlit "ts"));rewrite G,FLOOKUP_UPDATE;reflexivity. }
pose proof(lookup_to_commit _ _ bo addr _ _ Group Fields Copy Bound)as Seed.
set(e:=set_locals ps(dec_clock mid))in *.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log));rewrite G,FLOOKUP_UPDATE.
exact(journal_return q z lookup_body _ log (path_code _ _ (proj1 M0) _ _ RootQ) eq_refl Look Journal0). }
assert(StepE:kept_step start log z e bs tx msg fence first).
{ destruct Copy as [Ha Next1 Al Span B1 T1 D1 E1 Words];intros X RX.
split;[exact(reserved_tables_across_older_frame z e bs tx msg fence first hp (heap_next hp(n2w 56)) X RX Ha Next1 Al Span B1 T1 D1 E1 Words)|].
intros b0 len p I W0 _;apply Words.
pose proof RX as(h1 & _ & _ & _ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H1,Ha;rewrite Ha in H1;injection H1 as <-;destruct(Bounds b0 len I)as(_ & _ & Fit);unfold contained_word in W0;lia. }
pose proof(proj1(StepE _ TablesZ))as TablesE.
assert(Slot:joint_credit bo word e).
{ split;[exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj Je TablesE)|].
rewrite <-(proj2 JointZ);unfold gas_cell;apply W.
pose proof(settlement_floor z bo hp Group H)as Fit.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(kept_commit start e last bo word addr bs pl rows n arr tx log buf msg fence first v
(path_mapped _ _ _ _ Ms Child) Bound Slot Seed
(fun p x w Visit Cr=>Sites p x w(reached_trans _ _ _ _ _ _ Child Visit)Cr) Je TablesE CallRun)as(_ & StepL).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval]in Ret;injection Ret as _ <-.
assert(Returned:state_frame t=state_frame last)by exact(eq_trans (eq_trans End Finish) Frame).
assert(All:kept_step start log s t bs tx msg fence first).
{ refine(kept_trans start log s q t _ _ _ _ _ (kept_data start log s q _ _ _ _ _ eq_refl eq_refl eq_refl) _).
refine(kept_trans start log q z t _ _ _ _ _ StepZ (kept_trans start log z e t _ _ _ _ _ StepE
(kept_trans start log e last t _ _ _ _ _ StepL (kept_data start log last t _ _ _ _ _ _ _ _)))).
- exact(f_equal (@memory_globals _) Returned).
- exact(f_equal (@memaddrs 64 _) Returned).
- exact(f_equal (@be 64 _) Returned). }
exact(conj(proj1(All _ Tables0))All).
Qed.
End QYc.

Module Qbiu.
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
Import Qaz QbZ Qb2 QdY QY Qap.


Import alignment.
Import QdH QbI Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd3 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QET QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.



Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtb.
Import QHK Qdh.
Import Qjd.
Import QOM Q8z Qre QabS Qva QjX QPk.
Import Qej QcE QtV Qgc QTE QcF QcQ.
Import Qg5 Qk8 Qfu QpC Qdf QlW QcA.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import QJc QwT QWu.
Import panLang.
Open Scope N_scope.

 
Definition joined_parts (parts V:word 64->N->Prop)(b:word 64)(n:N):=parts b n \/V b n.
Definition cut_zones (zones:list_zones)(V:word 64->N->Prop):list_zones:=
fun ad k b n=>covers_list_region(zones ad k)b n /\forall p m,V p m ->segment_apart b n p m.

Lemma index_with_regions {F}(s:state 64 F)hp tab size stride parts (records:word 64->Prop)(V:word 64->N->Prop):
(forall p n b len,directory_table_piece s hp tab size stride parts p n ->V b len ->segment_apart p n b len) ->
builder_index s hp tab size stride parts(fun _ p=>records p) ->
builder_index s hp tab size stride (joined_parts parts V)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->
w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->gas_cell s tab 80=Word(n2w cap) ->
separated_segments parts tab stride ks ns ord cap ->separated_segments (joined_parts parts V)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n [Q|Q];[exact(Apart q n Q)|].
assert(Sep:forall c k,table_segment tab ks ns ord cap stride c k ->segment_apart q n c k).
{ intros c k S;destruct(Ceiling c k q n (ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap
(conj Layout(conj End(conj Min(conj Installed(conj Apart S)))))))))) Q)as[L|R];[now right|now left]. }
unfold table_outside_segment;repeat split;apply Sep;unfold table_segment;auto 6. }
destruct Index as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Apart)|(Pop & Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto))) Apart).
- right;destruct Pop as(ks & ns & ord & half & pos & next & Apart & Ready & Nx & Twice & Min & Ak & An & Ao & End).
split.
+ exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _ (proj1(proj1 Ready)) End ltac:(lia)(proj2(proj2(proj1 Ready) 80(n2w(2*half))ltac:(auto))) Apart).
+ destruct Rows as(nodes & next0 & N0 & N1 & Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag W future Same;apply(Values i v R Tag W future);intros p n x Q Cell;apply(Same p n x (or_introl Q) Cell).
Qed.

Theorem join_region_catalog {F}(s:state 64 F)hp dir parts records zones parts0 records0 zones0 (V:word 64->N->Prop):
catalog_directory s hp dir parts records zones ->catalog_directory s hp dir parts0 records0 zones0 ->
(forall b len,V b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall b len,V b len ->catalog_protected_region parts0 records0 zones0 b len) ->
let more:=joined_parts parts V in let rs:=necessary_record s hp dir in let zs:=cut_zones zones V in
catalog_directory s hp dir more rs zs /\
(forall b len,V b len ->catalog_protected_region more rs zs b len) /\
forall c k,catalog_protected_region parts records zones c k ->catalog_protected_region more rs zs c k.
Proof.
intros D D0 Fit Prot more rs zs.
pose proof(minimize_directory _ _ _ _ _ _ D)as(H & Name & Base & Bounds & Index & Lists).
assert(Away:forall c k p len,directory_read_piece s hp dir parts rs zones c k ->V p len ->segment_apart c k p len).
{ intros c k p len J In.
pose proof(region_piece_apart s hp dir parts0 records0 zones0 c k p len D0 (necessary_piece _ _ _ _ _ _ _ _ _ _ D0 J) (Prot p len In))as A.
unfold segment_apart in *;lia. }
split.
- refine(conj H(conj Name(conj Base(conj _ (conj _ _))))).
+ intros c k [J|J];[exact(Bounds c k J)|exact(Fit c k J)].
+ exact(index_with_regions s hp dir 20 24 parts rs V (fun c k p len J In=>Away c k p len (or_introl J) In)Index).
+ destruct Lists as[At Rc Cov Sep Pair Lim];constructor.
* intros ad A k;destruct(At ad A k)as(l & data & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span & Hd & Buf).
pose proof(proj2(proj2(proj2(proj2(proj2 D0)))))as [At0 _ _ _ _ _].
destruct(At0 ad (A _ _ _ D0) k)as(l0 & data0 & n0 & cap0 & Slot0 & W0 & _ & Cap0 & _ & _ & _ & Span0 & Hd0 & Buf0).
pose proof(eq_trans(eq_sym Slot)Slot0)as E;injection E as <-.
destruct W as(Wd & Wn & Wc),W0 as(Wd0 & Wn0 & Wc0).
pose proof(eq_trans(eq_sym Wd)Wd0)as E;injection E as <-.
pose proof(eq_trans(eq_sym Wc)Wc0)as E;injection E as E.
exists l,data,n,cap;do 8(split;[first[assumption|repeat split;assumption]|]).
assert(Lt:forall x,0<account_list_width k ->x*account_list_width k<=w2n heap_limit ->x<dimword 64).
{ intros x Pos X;pose proof(w2n_lt heap_limit);nia. }
assert(Ec:cap=cap0).
{ rewrite !N.mod_small in E by(apply Lt;[assumption|lia]);exact E. }
subst cap0.
assert(Clear:forall c m,covers_list_region(zones0 ad k)c m ->forall p q,V p q ->segment_apart c m p q).
{ intros c m (b & z & J & L & U) p q In.
pose proof(proj2(proj2(Prot p q In)) ad k b z (A _ _ _ D0) J)as X;unfold segment_apart in *;lia. }
split;[exists l,24;split;[split;[exact Hd|exact(Clear _ _ Hd0)]|lia]|].
exists data,(cap*account_list_width k);split;[split;[exact Buf|exact(Clear _ _ Buf0)]|lia].
* intros ad A;destruct(Rc ad A)as(c & n & J & B);exists c,n;split;[now left|exact B].
* intros ad k c n A ((b & m & J & L & U) & _).
destruct(Cov ad k b m A J)as(q & r & Old & Q & R);exists q,r;split;[now left|lia].
* intros ad peer k c n A B ((b & m & J & L & U) & _).
specialize(Sep ad peer k b m A B J);unfold segment_apart in *;lia.
* intros ad peer k j A B Diff c n q r ((b & m & J & L & U) & _) ((v & t & W & X & Y) & _).
specialize(Pair ad peer k j A B Diff b m v t J W);unfold segment_apart in *;lia.
* intros ad k c n A ((b & m & J & L & U) & _);specialize(Lim ad k b m A J);lia.
- split.
+ intros p len In;split;[exists p,len;split;[right;exact In|lia]|split].
* intros ad A;pose proof(Away ad 40 p len (or_intror(or_introl(conj A eq_refl))) In);unfold segment_apart in *;lia.
* intros ad k c n A (_ & Clear);specialize(Clear p len In);unfold segment_apart in *;lia.
+ intros c n ((b & m & J & L & U) & Ad & Zone);split;[exists b,m;split;[now left|lia]|split].
* intros ad A;exact(Ad ad (A _ _ _ D)).
* intros ad k q r A ((v & t & W & X & Y) & _).
specialize(Zone ad k v t (A _ _ _ D) W);unfold segment_apart in *;lia.
Qed.
End Qbiu.

Module QPv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp3 Qho Qb2 QJH QEV QkP QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Import Qaz.
Import Qio.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKJ QNr.

Import QT5 Qcp QFl QhZ Qta Qi4 Quk.

Import QVa Qpt Qi9 QmF.
Import QU9 Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVd Qbe QbW QbK Qds.
Import QtY QBm.
Import QDs QWu QfU Qku Qfu.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4.

Import QCB Qbm QbX QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QJJ QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.

Import QR3 QPD QJU Qpd Qfu QKq Qoq QOj.

Import QQ6 QL7 Qti.
Import QRG QRW QI2 QaD Qe6.
Import QSG QaB Qme QsB.
Import QaZ QbQ.
Import QJP QcR Qci Qay.
Import Qbq.
Import QTd QVb QDs QFO QaG.
Import QRN QRD QQo QVJ QlU.
Import QIq QRm QTZ QAt QTc Qi4 Qbu ProtectedGlobal QaW Qbh QU0 QVv Qbg QbZ.
Import QRo QH6.
Import HostMemory.
Import QTm Qah.

Import QVK.

Import QUT QWV Qam Qar QeF Qdn QtY QC5 QWt Qk8 Qnz Qm9 QAt QUP QiP.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QwT QsQ Qxe QYS QmJ QfU Qlg Qbd Qb2 Qe2.

 
Import QZg QY5 QYR QWk Qxi QYB QwE QLX QTH QY6 QUm QYw QNW QwP QVf QeX Qbt QbC Qa4 Qag Qbp Qcx Qsx Qbo Qbiu QY7 Qsg QQD QrN QaH QaQ QpC Qdf QHj QjX QJc Qcw QiP Qa2 Qar.
Import Qas QoF QbhH QTx QcA.

Import panLang.
Open Scope N_scope.

 
Definition loop_region (s:S)hp bo arr (V:word 64->N->Prop)(b:word 64)(len:N):=
V b len \/(b=bo /\len=receipt_region_size bo arr) \/
(exists dir parts zones,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) /\
directory_read_piece s hp dir parts (necessary_record s hp dir) zones b len) \/
(exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\
instance_ready s hp r /\instance_segments r b len) \/
(exists w item,witness_storage_cache s hp w item /\instance_segments item b len /\w2n arr+128<=w2n b).

Theorem loop_ready_restored (start s t:S)hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
tx log buf dir floor ceiling msg fence first (X:word 64->N->Prop):
let V:=vector_regions raw rdata rcap stable sdata scap in
mapped s ->w2n bs+80<=w2n bo ->Qxw.low_spot start pl ->
(forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->Qxw.low_spot start w) ->
loop_ready start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall b len p,loop_region s hp bo arr V b len ->contained_word b len p ->memory t p=memory s p) ->
(forall p,Qxw.low_spot start p ->w2n p+8<=w2n bs ->memory t p=memory s p) ->
(forall b len,loop_region s hp bo arr V b len ->X b len) ->
runtime_tables_owning t bs tx msg fence first X ->
runtime_message_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
runtime_catalog_before t bs pl rows n bo arr tx log buf c dir floor ceiling ->
system_builder_geometry s bs tx arr buf floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
loop_ready start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs t /\
forall b len,loop_region t top bo arr V b len ->loop_region s hp bo arr V b len.
Proof.
intros V M Order PlLow WorldLow (Live & h & Lim & At & _ & Slot) H Top Span D B Keys Ws High Low Own Tx Group Scan Geo Jn Sk.
pose proof At as(Ptr & _);unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(fun b len=>vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(_ & Cat & SlotR & SlotS & FitR & FitS & Heads & Tail & (VLow & Rows & Index & W) & Cache).
destruct W as(d0 & parts0 & records0 & zones0 & buf0 & floor0 & W & Protect).
pose proof W as(Dir0 & _ & Addr0 & Range0 & _).
pose proof Cat as((Bs & Pl88 & PlBs & RowsLow & RowsEnd & Pay48 & Pay56) & (idx & Out) & Idx & _).
pose proof Out as(ho & key & log0 & hdr & tab0 & Ho & Ks & Js & Jc & _ & _ & BoLow & BoArr & Fields & _).
assert(Small:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(BoWord:forall off,off<=80 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w).
{ intros off O;apply(High bo(receipt_region_size bo arr));[right;left;auto|].
unfold contained_word,receipt_region_size;rewrite frame_slot_offset by lia;lia. }
assert(PlWord:forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w).
{ intros off O;assert(E:w2n(pl+n2w off)%w=w2n pl+off)by(apply frame_slot_offset;pose proof(w2n_lt bs);destruct O as[-> | ->];lia).
apply Low;[apply(Qags.low_spot_up start pl);[exact PlLow|lia]|destruct O as[-> | ->];lia]. }
assert(HeadWord:forall l,V l 24 ->forall a,header_word l a ->memory t a=memory s a).
{ intros l In a (off & O & ->);apply(High l 24);[left;exact In|].
pose proof(Fit l 24 In);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct O as[->|[->| ->]];lia).
destruct O as[->|[->| ->]];lia. }
assert(Vr:V raw 24)by(left;auto).
assert(Vs:V stable 24)by(right;right;left;auto).
 
pose proof Live as(h1 & world & item & P1 & Work & Wc & Place & Gap).
unfold heap_ptr_at in P1;rewrite H in P1;injection P1 as <-.
pose proof Wc as(WsName & (WsDom & WsSlot) & ItemWidth & ItemRoom & ItemReady).
pose proof(WorldLow world WsName)as WLow.
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (proj1 Work)) Wc)as CFit.
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & bound & kinds & live & child & Eq & TabEnd & BoundLe & Graph).
unfold gas_cell in WsSlot;rewrite Eq in WsSlot;injection WsSlot as ETab;rewrite <-ETab in ItemRoom;pose proof(f_equal (@w2n 64) ETab)as NTab.
assert(CacheWord:forall p k,cache_regions world item p k ->forall a,contained_word p k a ->memory t a=memory s a).
{ intros p k Reg a In;destruct Reg as[(-> & ->)|Sg].
- apply Low;[apply(Qags.low_spot_up start world);[exact WLow|unfold contained_word in In;lia]|unfold contained_word in In;lia].
- pose proof(instance_segment_after_header s hp item ItemReady p k Sg)as Head;unfold contained_word in In.
destruct(Gap p k Sg)as[E|(E & _)].
+ apply Low;[apply(Qags.low_spot_up start world);[exact WLow|lia]|lia].
+ apply(High p k);[do 4 right;exists world,item;exact(conj Wc(conj Sg E))|exact In]. }
assert(NewCache:witness_storage_cache t top world item)
by exact(cache_regions_frame s t hp top world item Wc (proj1 Span) Ws D B (fun p k a R I=>CacheWord p k R a I)).
 
pose proof Tx as(ht & old & fresh & warm & Ht & Al & Lt & _ & _ & _ & _ & _ & Bt & Tt & Ro & Rf & Rw & RGroup & _ & XFit).
unfold heap_ptr_at in Ht;rewrite Top in Ht;injection Ht as <-.
assert(RowApart:represented_rows t bs (fun items=>forall r,List.In r items ->apart_from X r)).
{ intros h items Bind Ready r In.
assert(E:items=old).
{ refine(bound_reusable_rows_unique t h top bs _ items old Bind Ro _ _).
- intros q Q;exact(fresh_instance_is_reusable t h q (Ready q Q)).
- intros q Q;exact(proj1(proj1 RGroup q ltac:(apply in_or_app;left;apply in_or_app;now left))). }
subst items;exact(proj2(proj1 RGroup r ltac:(apply in_or_app;left;apply in_or_app;now left))). }
assert(NewLive:entry_cache start t bs arr).
{ exists top,world,item;split;[exact Top|split;[exact Work|split;[exact NewCache|split]]].
- exists lo,hi;split;[exact Min|].
refine(cache_bounded_frame s t world bs lo hi tab Forest Eq _ _).
+ exact ItemRoom.
+ intros a A1 A2;apply Low;[apply(Qags.low_spot_up start world);[exact WLow|lia]|lia].
- intros b len Sg;destruct(Gap b len Sg)as[E|(E & _)];[now left|right;split;[exact E|]].
intros h items Bind Ready r In c0 k0 Sc.
refine(RowApart h items Bind Ready r In b len c0 k0 _ Sc).
apply Own;do 4 right;exists world,item;exact(conj Wc(conj Sg E)). }
 
assert(Kin:forall k,List.In k [strlit "journal";strlit "bal_key_buf";strlit "bal_accounts";builder_index_name false;sk_key;strlit "journal_cap";strlit "bs";strlit "bo"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;apply Keys;unfold decoder_catalog_globals;cbn[List.In]in I |-*;tauto. }
destruct Geo as [GBuf GOrder GKeyEnd GBase GAlign GHigh GFloor].
pose proof(minimize_directory _ _ _ _ _ _ Dir0)as Mini.
assert(NewDir:catalog_directory t top d0 parts0 (necessary_record s hp d0) zones0).
{ refine(catalog_directory_piece_frame s t hp top d0 parts0 parts0 _ zones0 Mini M D B Top (proj1 Span)(or_introl eq_refl) _ _).
- apply Kin;cbn;tauto.
- intros b len Pc a In;refine(High b len a _ In);right;right;left;exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|exact Pc]. }
assert(Protect0:forall b len,V b len ->catalog_protected_region parts0 (necessary_record s hp d0) zones0 b len).
{ intros b len In;destruct(Protect b len In)as(C1 & C2 & C3);split;[exact C1|split].
- intros ad A;exact(C2 ad(A _ _ _ Dir0)).
- intros ad k p l A;exact(C3 ad k p l(A _ _ _ Dir0)). }
assert(IndexSame:forall r,FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address r)) ->instance_ready t top r ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\instance_ready s hp r).
{ intros r Nm Ready.
destruct Idx as(h1 & log1 & buf1 & items & r0 & Old1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Nm0 & _ & _ & Ready0 & _).
unfold heap_ptr_at in Old1;rewrite H in Old1;injection Old1 as <-.
assert(ReadyT:instance_ready t top r0).
{ pose proof Ready0 as(Base & Wd & Wide & Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r0) _ Content (proj1 Span) Wd eq_refl D B _).
intros b len a Seg Word;refine(High b len a _ Word);do 3 right;left;exists r0;split;[exact Nm0|split;[exact Ready0|exact Seg]]. }
assert(E:r=r0).
{ apply(reusable_address_unique t top top r r0 (fresh_instance_is_reusable t top r Ready)(fresh_instance_is_reusable t top r0 ReadyT)).
rewrite(Kin(builder_index_name false))in Nm by(cbn;tauto);rewrite Nm0 in Nm;injection Nm as E;now symmetry. }
subst r;exact(conj Nm0 Ready0). }
assert(CacheSame:forall w it,witness_storage_cache t top w it ->w=world /\it=item).
{ intros w it (L1 & (_ & L2) & _ & _ & L3);destruct NewCache as(N1 & (_ & N2) & _ & _ & N3).
rewrite N1 in L1;injection L1 as <-;unfold gas_cell in L2,N2;rewrite N2 in L2;injection L2 as E;split;[reflexivity|].
exact(reusable_address_unique t top top it item (fresh_instance_is_reusable t top it L3)(fresh_instance_is_reusable t top item N3)(eq_sym E)). }
split.
2:{ intros b len [R|[R|[R|[R|R]]]].
- now left.
- right;now left.
- right;right;left;destruct R as(dn & ps & zs & Nm & Pc).
assert(dn=d0)by(rewrite(proj1(proj2 NewDir))in Nm;now injection Nm);subst dn.
exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|].
refine(directory_read_piece_origin s t hp top d0 parts0 parts0 _ zones0 Mini _ b len (necessary_piece _ _ _ _ _ _ _ _ _ _ NewDir Pc)).
intros p k J a In;refine(High p k a _ In);right;right;left;exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|exact J].
- do 3 right;left;destruct R as(r & Nm & Ready & Sg);destruct(IndexSame r Nm Ready)as(Q1 & Q2);exists r;auto.
- do 4 right;destruct R as(w & it & Wt & Sg & Hb);destruct(CacheSame w it Wt)as(-> & ->).
exists world,item;exact(conj Wc(conj Sg Hb)). }
split;[exact NewLive|exists top;split;[exact(proj2 Span)|]].
 
assert(NewCat:prior_withdrawal_catalog t bo arr pl rows n bs c).
{ refine(reusable_system_catalog_after_return s t bs pl rows n bo arr tx log buf c dir floor idx idx ceiling msg fence first
ltac:(constructor;assumption) Out _ Bs Jn _ _ _ Group Scan).
- exact Sk.
- intros k I;apply Kin;cbn[List.In]in I |-*;tauto.
- destruct Fields as(F1 & F2 & F3 & F4);split;[rewrite Kin by(cbn;tauto);exact F1|split;[exact F2|split]].
+ destruct F3 as(hf & Hf & Fl);unfold heap_ptr_at in H;rewrite H in Hf;injection Hf as <-.
exists top;split;[exact Top|lia].
+ intros off v In;destruct(F4 off v In)as(O & Dm & Cell);split;[exact O|split;[rewrite D;exact Dm|]].
unfold gas_cell in *;rewrite BoWord by lia;exact Cell.
- split;[rewrite Kin by(cbn;tauto);exact Bs|do 4(split;[assumption|])].
unfold gas_cell in *;rewrite !PlWord by tauto;exact(conj Pay48 Pay56). }
split;[split;[exact Top|split;[exact NewCat|]]|split].
2:{ intros h items Bind Ready q Q b bytes Sg.
refine(RowApart h items Bind Ready q Q bo _ b bytes _ Sg);apply Own;right;left;auto. }
2:{ unfold gas_cell in *;rewrite BoWord by lia;exact Slot. }
split;[split;[rewrite D;exact(proj1 SlotR)|unfold gas_cell;rewrite BoWord by lia;exact(proj2 SlotR)]|].
split;[split;[rewrite D;exact(proj1 SlotS)|unfold gas_cell;rewrite BoWord by lia;exact(proj2 SlotS)]|].
split;[apply(vector_fits_keep s t _ _ _ _ hp top);[exact(HeadWord raw Vr)|exact Span|exact FitR]|].
split;[apply(vector_fits_keep s t _ _ _ _ hp top);[exact(HeadWord stable Vs)|exact Span|exact FitS]|].
split;[exact Heads|split;[exact Tail|split]].
- split;[exact VLow|split;[|split]].
+ intros h items Bind Ready r In b n0 c0 k0 Vb;exact(RowApart h items Bind Ready r In b n0 c0 k0(Own b n0(or_introl Vb))).
+ intros r Nm Ready;destruct(IndexSame r Nm Ready)as(Q1 & Q2);exact(Index r Q1 Q2).
+ pose proof NewCat as(_ & _ & _ & hw & dw & pw & rw & zw & bufw & fw & DirW & Views & AddrW & RangeW & BufW & KeyEndW & Pr1 & Pr2 & Pr3 & Pr4).
pose proof(proj1 DirW)as Hw;unfold heap_ptr_at in Hw;rewrite Top in Hw;injection Hw as <-.
assert(dw=d0)by(pose proof(proj1(proj2 DirW))as E1;pose proof(proj1(proj2 NewDir))as E2;rewrite E1 in E2;now injection E2);subst dw.
destruct(join_region_catalog t top d0 pw rw zw parts0 (necessary_record s hp d0) zones0 V DirW NewDir)as(J & JV & JP).
{ intros b len In;pose proof(proj1(proj2(proj2(proj2 Dir0))));pose proof(VLow b len In);pose proof(Fit b len In).
destruct(XFit b len (Own b len(or_introl In)))as(X1 & X2 & X3);lia. }
{ exact Protect0. }
exists d0,(joined_parts pw V),(necessary_record t top d0),(cut_zones zw V),bufw,fw;split;[|exact JV].
split;[exact J|split;[split|split]].
* intros its Bind Ready r In b len Sg;exact(JP b len(proj1 Views its Bind Ready r In b len Sg)).
* intros r Nm Ready b len Sg;exact(JP b len(proj2 Views r Nm Ready b len Sg)).
* destruct AddrW as(Q1 & Q2 & Q3);split;[exact Q1|split].
-- intros ad A;exact(Q2 ad(A _ _ _ DirW)).
-- intros ad k b len A ((q & r & J0 & L & U) & _);specialize(Q3 ad k q r(A _ _ _ DirW)J0);lia.
* exact(conj RangeW(conj BufW(conj KeyEndW(conj(JP _ _ Pr1)(conj(JP _ _ Pr2)(conj(JP _ _ Pr3)(JP _ _ Pr4))))))).
- intros w0 it Lv b len Sg Hb p k In.
destruct(CacheSame w0 it Lv)as(-> & ->).
exact(Cache world item Wc b len Sg Hb p k In).
Qed.
End QPv.

Module QZu.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import panSem panProps.
Import alist.
Import Base Classical.
Import words.
Import extra.
Import option.
Import alignment.
Import asm.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import HostMemory.
Import Classical.
Import panProps.
Import Qaw QSh Qdc QP8 Qas QY QT QAf Qzs QU QaE QQ QRU Qab Qbd QJ QhW Qac QbK QG0 QWF QXw QQy Qtg QfU Qhu Qhq QT6 QaH QML QN Qam Qar QtX Qaz QaJ Qad QaR Qb0 Qag QYC QXW QHd QEM QbP QaA Qik QcZ QpZ Qaf QYU QHC Qeu Qbx Qbk Qao QsX Qae QUH QLY QSi Qav Qap Qak Qv8 Qdh Qcy Qai QIu Qg6 Qpq Qaa QaQ Qmw QG QE2 QHB QYV QYq Qkj QJX QYW QXi Qa5 Qa9 Qi4 QYD QYX ReceiptHistoryRelocationStep QWj ReceiptHistoryCoveredDestroy Qa7 QOZ.
Import QFJ.
Import QPs.
Import Qk6.
Import Qbi.
Import Qye.
Import QOF.
Import QZ.

Import panLang.
Import Qbb.
Import Qah.
Open Scope N_scope.
Import QU Qaw QlL Qas QT Qbl Qap QaU Qak QQ Qab Qai QeH QJ QaY QXg QQI QRv QWE QqS QXt QdB QgM Qaa QN Qkf QG Qaz QdJ Qdp QjH Qdc Qiz QbH QcQ Qam QaQ QiF QAf Qzs QwX QVN Qhh QSH QEM Qad Qbk QaR Qw7 QfB Qik QY QMw QcP QZ QS6 Qac QXT Qq7 QX0 QXJ QS0 QaJ QU3 QYa QX1 QYc Qd9 QrQ.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation commit_body := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation credit_body := (function_body guestFn_create_ether).
Local Abbreviation lookup_body := (function_body guestFn_get_account).
Local Definition account_row:=Build_record_table 16 20 24 32.

 
Theorem owned_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start lookup_body en ->reached QG.entry_call start lookup_body en ->
evaluate(lookup_body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->
registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Query Reg Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(B:owns bs 80)by(apply Included;left;left;left;left;auto).
assert(X:owns tx 72)by(apply Included;left;left;right;auto).
exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included (ex_intro _ key(conj Arg Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) en lower bs tx msg fence first owns key
(path_mapped _ _ _ _ M Root) B X Arg Query) Reg Links).
Qed.

Theorem registered_credit input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) s t rv target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
under_output start credit_body s ->reached QG.entry_call start credit_body s ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word s(strlit "addr")target ->owned_query 20 owns target ->
creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->w2n(block_key_address bs)+64<=w2n arr+128 ->
reg s ->reg t.
Proof.
intros D0 start reg U P Nib Sponge PlBs (out & Out & Under) Root Run Cut Room Included Target Query (Jn & Cap) Geo KeyG KeyEnd (Reg & Links).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D0)(declaration_domain guestAst _ s0 D0)).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof(reached_root credit_body s)as Site.
assert(Low:w2n pl<=floor /\w2n pl<=w2n arr+128)by(destruct Geo as(G1 & G2 & G3 & G4 & G5);lia).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
rewrite(proj1 Ms) in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L)as(addr & -> & Addr & _).
assert(Key:has_word s(strlit "addr")addr).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some[ValWord addr])in A.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)(strlit "addr"))eqn:K;[injection A as ->;exact K|discriminate A]. }
unfold has_word in Target,Key;rewrite Key in Target;injection Target as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Look)as Tl.
set(q:=set_locals ls(dec_clock s))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Enter)as RootQ.
destruct(owned_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns q z ret addr
D0 U P Nib Sponge PlBs (proj1 Low)(proj2 Low) (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ Under Enter))) RootQ Look ltac:(lia) Room Included Addr Query
(registered_message_frame s q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg)
(caller_table_links_frame s q eq_refl Links))as(RegZ & LinksZ).
pose proof(proj1 RegZ)as TablesZ.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof TablesZ as(hp & old & fresh & warm & H & _ & Hi & _).
assert(AddrB:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(account_update_with_address _ s b fin hp rv addr AddrB Ms Next H Hi Rest)as(mid & post & At & After & Finish & _ & (G & W) & Range & Dom & Byte & AddrMid).
assert(Hp:heap_ptr_at mid(heap_next hp(n2w 56)))by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0))) mid post rv eq_refl After)as(u & Invoke & Ret).
destruct(returning_local_call mid u None(strlit "modify_state_commit")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached credit_body s (Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached credit_body s body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & Args & D & _).
assert(Fn2:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body mid _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Ms) _ _ At) Fn2 D)as ->.
assert(Bound:has_word (set_locals ps(dec_clock mid))(strlit "addr")addr).
{ unfold args in Args;cbn[extra.OPT_MMAP eval] in Args.
unfold has_word in AddrMid;rewrite AddrMid in Args.
destruct(FLOOKUP(locals mid)(strlit "a"))as[value|];[|discriminate Args];injection Args as <-.
unfold lookup_code in D;rewrite (path_code _ _ (proj1 Ms) _ _ At),Fn2 in D.
destruct(_ && _)%bool in D;[injection D as Eps Er;subst ps sh;reflexivity|discriminate D]. }
assert(Copy:table_heap_frame z (set_locals ps(dec_clock mid)) hp(heap_next hp(n2w 56))).
{ constructor;[exact H|exact Hp| | | | |exact Dom|exact Byte|exact W].
- unfold heap_next;apply aligned_align.
- lia.
- change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals b)(strlit "ts"));rewrite G,FLOOKUP_UPDATE;reflexivity. }
set(e:=set_locals ps(dec_clock mid))in *.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Included;right;auto).
pose proof(path_mapped _ _ _ _ Ms Child)as Me.
assert(Mz:mapped z).
{ pose proof(path_mapped _ _ _ _ Ms Enter)as Mq;destruct(evaluate_invariants _ _ _ _ Look)as(Dz & _ & _ & _ & _ & _ & Cz & _).
split;[rewrite Cz;exact(proj1 Mq)|rewrite Dz;exact(proj2 Mq)]. }
assert(Name:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals e)k0=FLOOKUP(globals z)k0).
{ intros k0 Ne;change(FLOOKUP(globals mid)k0=FLOOKUP(globals b)k0);rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[congruence|reflexivity]. }
assert(RegE:registered_heap e bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(registered_table_heap_frame z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp (heap_next hp(n2w 56)) Mz RegZ Owned Room Copy _ _);apply Name;discriminate. }
pose proof(payment_runtime_frame z e bs tx msg fence first owns hp (heap_next hp(n2w 56)) TablesZ Copy LinksZ)as LinksE.
assert(Keep:forall k0,(k0=strlit "journal" \/k0=strlit "journal_cap" \/k0=strlit "sk_buf") ->FLOOKUP(globals e)k0=FLOOKUP(globals s)k0).
{ intros k0 K0;rewrite Name by(destruct K0 as[->|[->| ->]];discriminate).
assert(C:forallb(fun g=>forallb(Qah.entry_ok g after_init_name)(functions guestAst) && keeps_key g after_init_name lookup_body)
[strlit "journal";strlit "journal_cap";strlit "sk_buf"]=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in C;specialize(C k0 ltac:(cbn;destruct K0 as[->|[->| ->]];tauto)).
apply Bool.andb_true_iff in C as(C1 & C2).
exact(run_keeps_key k0 _ C1 (lookup_body,q)(path_code _ _ (proj1 M0) _ _ RootQ) C2 _ z Look). }
assert(NamesE:creation_journal_names e log)by(split;rewrite Keep by tauto;assumption).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Run CallRun)as Tc.
assert(Last:registered_heap last bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links last).
{ refine(payment_mutable_commit e last lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns addr v
Me Bound Query Included Room NamesE Geo _ RegE CallRun ltac:(lia) LinksE).
intros u0 v0 value At0 R0 L0 Eval0 T0.
pose proof(transfer_table_bindings_at_reached e u0 commit clear_storage (or_introl eq_refl)(proj1 Me) At0)as Bind.
refine(payment_destroy_storage u0 v0 lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value
(path_mapped _ _ _ _ Me At0) Included Room _ Geo _ KeyEnd R0 Eval0 T0 L0).
- split;rewrite Bind;first[exact(proj1 NamesE)|exact(proj2 NamesE)|cbn[transfer_table_bindings List.map List.In];tauto].
- rewrite Bind by(cbn[transfer_table_bindings List.map List.In];tauto);rewrite Keep by tauto;exact KeyG. }
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval]in Ret;injection Ret as _ <-.
assert(Returned:state_frame t=state_frame last)by exact(eq_trans (eq_trans End Finish) Frame).
exact(conj(registered_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Returned (proj1 Last))
(caller_table_links_frame last t Returned (proj2 Last))).
Qed.
End QZu.

Module QIh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcw Qby QhU Qdf Qds QjV Qp3 Qho Qb2 QJH QEV QkP QJ Qad QZ Qav QaP Qai Qac QdA QaI Qap QQ QG QN QT Qaf Qab Qdy Qae Qax QcM Qah Qbv Qdr QaN Qpt Qi9 QHm.
Import Qaz.
Import Qio.
Import QbR.
Import Qcx.
Import QgV.
Import Qgh.
Import QpC.
Import Qsg.
Import Qcg.
Open Scope N_scope.

Import Qam Qaj QY QbZ QKJ QNr.

Import QT5 Qcp QFl QhZ Qta Qi4 Quk.

Import QVa Qpt Qi9 QmF.
Import QU9 Qbj QaX Qar QiM Qlg Qbd QFj QaJ Qa2 Qa3 Qdu Qby.
Import QVd Qbe QbW QbK Qds.
Import QtY QBm.
Import QDs QWu QfU Qku Qfu.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qak QM5 QKj Qcj QL3 QFi QJd Qdv QdR QkI QJ Qan Qa9 QU QG QQ QN QT Qaa Qav Qai Qfb Qdk Qae Qad QeU Qat QM4.

Import QCB Qbm QbX QbF Qor QaI QaC Qaj QY Qap QbN Qbc Qga Qah QZ.
Import QLC Qb4 Qao QwU.
Import QM7 QNP QiQ Qab QNn QbU Qkp.
Import QdK QKx Qqq Qch Que QLU QN7 Qce Qcl QaN QLf QJJ QeT.
Import QKr QgY QNv QNo QaL Qac.
Import QgS QOs QO7 QOt Qmb Qo3 QNc QLG QM6 Qd5.
Import Qub QCb QsU Qxo QcD Qba.

Import QR3 QPD QJU Qpd Qfu QKq Qoq QOj.

Import QQ6 QL7 Qti.
Import QRG QRW QI2 QaD Qe6.
Import QSG QaB Qme QsB.
Import QaZ QbQ.
Import QJP QcR Qci Qay.
Import Qbq.
Import QTd QVb QDs QFO QaG.
Import QRN QRD QQo QVJ QlU.
Import QIq QRm QTZ QAt QTc Qi4 Qbu ProtectedGlobal QaW Qbh QU0 QVv Qbg QbZ.
Import QRo QH6.
Import HostMemory.
Import QTm Qah.

Import QVK.

Import QUT QWV Qam Qar QeF Qdn QtY QC5 QWt Qk8 Qnz Qm9 QAt QUP QiP.
Import Qaw QSh Qdc QP8 Qas QAf Qzs QaE QRU QhW QG0 QWF QXw QQy Qtg Qhu Qhq QT6 QaH QML QtX QaR Qb0 Qag QYC QXW QHd QEM QbP QaA Qik QcZ QpZ QYU QHC Qeu Qbx Qbk QsX QUH QLY QSi Qv8 Qdh Qcy QIu Qg6 Qpq QaQ Qmw QE2 QHB QYV QYq Qkj QJX QYW QXi Qa5 QYD QYX ReceiptHistoryRelocationStep QWj ReceiptHistoryCoveredDestroy Qa7 QOZ QFJ QPs Qk6 Qbi Qye QOF Qbb QrQ QlL Qd9 Qbl QaU QeH QaY QXg QQI QRv QWE QqS QXt QdB QgM Qkf QdJ Qdp QjH Qiz QbH QcQ QiF QwX QVN Qhh QSH Qw7 QfB QMw QcP QS6 QXT Qq7 QX0 QXJ QS0 QU3 QYa QX1 QYc QPv QZu QwT QsQ Qxe QUs QLy Qsx.
Import alignment.
Import panLang.
Import QIZ.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation credit_body := (function_body guestFn_create_ether).
Local Abbreviation low_spot:=Qxw.low_spot.

Example credit_heap_checks:check_marks [] credit_body=true /\writes_other_heap credit_body=true /\
excludes_site mem_init_mark after_memory_init credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example credit_key_checks:
forallb(fun g=>forallb(Qah.entry_ok g receipt_family_member)(functions guestAst) && keeps_key g receipt_family_member credit_body)
(strlit "ws"::strlit "ts"::decoder_catalog_globals)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma loop_region_above (s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:
let V:=vector_regions raw rdata rcap stable sdata scap in
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
forall b len,loop_region s hp bo arr V b len ->w2n bo<=w2n b.
Proof.
intros V (H & Cat & _ & _ & _ & _ & _ & _ & (Low & _ & _ & dir & parts & records & zones & buf & floor & (Dir & _ & Addr & Range & _) & _) & _) b len R.
pose proof Cat as(_ & (idx & h0 & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & BoEnd & _) & (h & log & buf0 & items & r & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Name & _ & RLow & RReady & _) & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct R as[R|[(-> & _)|[(d & ps & zs & Nm & Pc)|[(q & Nm & Ready & Sg)|(w & it & _ & _ & High)]]]].
- specialize(Low b len R);lia.
- lia.
- assert(d=dir)by(rewrite(proj1(proj2 Dir))in Nm;now injection Nm);subst d.
pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Addr b len (necessary_piece _ _ _ _ _ _ _ _ _ _ Dir Pc));lia.
- pose proof(instance_segment_after_header s hp q Ready b len Sg)as Head.
rewrite Name in Nm;injection Nm as E;rewrite <-E in Head;lia.
- lia.
Qed.

Section Settled.
Context (start:S)(bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs:word 64)
(tx log buf dir:word 64)(floor:N)(msg fence first packet stop:word 64)(owns:word 64->N->Prop)
(held:word 64->word_lab 64->Prop).
Let V:=vector_regions raw rdata rcap stable sdata scap.
Let ready:=loop_ready start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.

 
Definition settled (u:S):=
ready u /\
registered_heap u bs pl rows n bo arr tx log buf c dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links u /\
(exists hp,heap_ptr_at u hp /\forall b len,loop_region u hp bo arr V b len ->owns b len) /\
creation_journal_names u log /\FLOOKUP(globals u)(strlit "bal_key_buf")=Some(ValWord buf) /\
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\
forall p v,held p v ->memory u p=v.

 
Definition settled_order:=
(forall b len,base b len ->owns b len) /\w2n msg+176<=w2n packet /\
creation_journal_bounds bs tx log bo arr floor /\w2n(block_key_address bs)+64<=w2n bo /\
storage_key_order bs tx /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
low_spot start pl /\w2n pl<=w2n bs /\
forall p v,held p v ->exists b len,owns b len /\contained_word b len p /\w2n log+journal_bytes<=w2n b /\w2n(block_key_address bs)+64<=w2n b.

 
Definition credited (target:word 64):=
88<=w2n target /\w2n target+27<=w2n bs+80 \/aligned 3 target /\owns target 24.

End Settled.

Theorem settled_credit input ctxt s0 k lower out en u v rv target bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
tx log buf dir floor msg fence first packet stop owns held:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out tx_body en ->
lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
reached tx_body en credit_body u ->settled_order start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->
(forall w,FLOOKUP(globals u)(strlit "ws")=Some(ValWord w) ->low_spot start w) ->
has_word u(strlit "addr")target ->credited bs owns target ->
evaluate(credit_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held u ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held v.
Proof.
intros D start U P Out UnderEn Limit BoName Visit (Base & Room & Geo & KeyBo & KeyTx & BufLo & BufAl & BufHi & PlLow & PlBs & HeldAt) World Addr Target Run Cut
(Ready & Reg & Links & (hp & H & Region) & Names & BufG & Sk & Held).
assert(M0:mapped start)by(exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
pose proof(reached_trans _ _ _ _ _ _ Out (reached_trans _ _ _ _ _ _ UnderEn Visit))as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Mu.
pose proof Geo as(G1 & G2 & G3 & G4 & G5).
pose proof PlLow as(PlSp & PlNib & _).
pose proof Reg as(Tables & Packet).
assert(Msg:runtime_message_tables u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by exact(runtime_table_restriction u bs tx msg fence first owns _ (fun b len I=>Base b len(or_introl I)) Tables).
assert(P88:owns(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;split;reflexivity).
pose proof Tables as(h1 & o1 & f1 & w1 & Ptr1 & _ & Lim1 & _ & _ & _ & _ & _ & Bs1 & Ts1 & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Ptr1;rewrite H in Ptr1;injection Ptr1 as <-.
assert(Query:owned_query 20 owns target).
{ destruct Target as[(T1 & T2)|(Al & Own)];[|exact(created_address_owned u bs tx msg fence first target owns Tables Own Al)].
pose proof(w2n_lt(block_key_address bs))as KLt;pose proof(w2n_lt tx)as TLt.
split;[lia|].
intros a(j & J & ->);exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;rewrite(query_cell_address target 20 j ltac:(lia) J);lia. }
assert(Group:settlement_group u bo)by(exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj(proj1 Names)Msg)).
assert(Site:credit_site_ready u target).
{ refine(credit_address_ready u bo target Group (payment_fields_from_links u bo Group Links) _).
intros b0 t0 B0 T0;rewrite Bs1 in B0;injection B0 as <-;rewrite Ts1 in T0;injection T0 as <-.
destruct Target as[(_ & T2)|(Al & Own)];[left;exact T2|right;exists msg,fence,first;split;[exact Al|exists owns;exact(conj Tables Own)]]. }
destruct Ready as(Live & h2 & Lim2 & At & Rows & Slot).
pose proof(proj1 At)as Ptr2;unfold heap_ptr_at in Ptr2;rewrite H in Ptr2;injection Ptr2 as <-.
pose proof(fun p x w Vx Cx=>settlement_journal input ctxt s0 k en bo lower D U P (reached_trans _ _ _ _ _ _ Out UnderEn) Limit BoName p x w (reached_trans _ _ _ _ _ _ Visit Vx) Cx)as Clear.
destruct(kept_credit input ctxt s0 k lower bo (Word rcs) u v rv target bs pl rows n arr tx log buf msg fence first
D U P Root Run Cut Addr Site (conj Group Slot) Clear (conj (N.le_trans _ _ _ PlSp PlBs) G1) ltac:(lia) (proj1 Names) Msg)as(MsgV & Step).
destruct(registered_credit input ctxt s0 k lower bs pl rows n bo arr tx log buf c dir floor msg fence first packet stop owns u v rv target
D U P PlNib PlSp PlBs (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ UnderEn Visit))) Root Run Cut Room Base Addr Query Names Geo Sk ltac:(lia) (conj Reg Links))
as(RegV & LinksV).
destruct(Step owns Tables)as(TablesV & Keep).
assert(Keys:forall g,List.In g(strlit "ws"::strlit "ts"::decoder_catalog_globals) ->FLOOKUP(globals v)g=FLOOKUP(globals u)g).
{ intros g In;pose proof credit_key_checks as Ck;rewrite List.forallb_forall in Ck;specialize(Ck g In);apply Bool.andb_true_iff in Ck as(Ca & Cb).
exact(run_keeps_key g _ Ca (credit_body,u)(proj1 Mu) Cb _ v Run). }
assert(Dec:forall g,List.In g decoder_catalog_globals ->FLOOKUP(globals v)g=FLOOKUP(globals u)g)by(intros;apply Keys;cbn;tauto).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct credit_heap_checks as(Ck1 & Ck2 & Ck3).
destruct(returning_marked_heap_floor _ u v (w2n hp) _ (proj1 Mu) Ck1 Ck2 Ck3 (ex_intro _ hp(conj H(conj(N.le_refl _)Lim1))) Run)as(top & Top & Span).
pose proof(loop_region_above u hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap At)as Above.
destruct(loop_ready_restored start u v hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
tx log buf dir floor (w2n top) msg fence first owns)as(ReadyV & Back);try assumption.
- lia.
- split;[exact Live|exists hp;exact(conj Lim2(conj At(conj Rows Slot)))].
- apply Keys;now left.
- intros b len p R I;refine(Keep b len p (Region b len R) I (or_introl _));specialize(Above b len R);lia.
- intros p Lo End;refine(Keep _ _ p P88 _ (or_intror(conj End Lo))).
destruct Lo as(Lo & _);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- exact(registered_catalog_at_heap v bs pl rows n bo arr tx log buf c dir floor packet (w2n stop-w2n packet) top Top (proj2 RegV)).
- constructor;first[assumption|lia].
- exact(proj1 Names).
- split;[exact ReadyV|split;[exact RegV|split;[exact LinksV|split]]].
+ exists top;split;[exact Top|intros b len R;exact(Region b len(Back b len R))].
+ destruct Names as(N1 & N2);split;[|split;[|split]];try split;try(rewrite Dec by(cbn;tauto);assumption).
intros p w Hw;destruct(HeldAt p w Hw)as(b & len & In & W & L1 & L2).
rewrite(Keep b len p In W (or_introl(conj L1 L2)));exact(Held p w Hw).
Qed.
End QIh.
