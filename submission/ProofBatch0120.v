From Candidate Require Import ProofBatch0054 ProofBatch0009 ProofBatch0000 ProofBatch0083 ProofBatch0004 ProofBatch0053 ProofBatch0023 ProofBatch0014 ProofBatch0005 ProofBatch0076 ProofBatch0055 ProofBatch0057 ProofBatch0074 ProofBatch0043 ProofBatch0047 ProofBatch0013 ProofBatch0044 ProofBatch0119 ProofBatch0037 ProofBatch0084 ProofBatch0073 ProofBatch0058 ProofBatch0080 ProofBatch0072 ProofBatch0063 ProofBatch0024 ProofBatch0066 ProofBatch0059 ProofBatch0008 ProofBatch0079 ProofBatch0045 ProofBatch0036 ProofBatch0100 ProofBatch0006 ProofBatch0064 ProofBatch0070 ProofBatch0082 ProofBatch0042 ProofBatch0015 ProofBatch0018 ProofBatch0029 ProofBatch0086 ProofBatch0016 ProofBatch0026 ProofBatch0046 ProofBatch0056 ProofBatch0065 ProofBatch0051 ProofBatch0052 ProofBatch0048 ProofBatch0089 ProofBatch0012 ProofBatch0034 ProofBatch0001 ProofBatch0071 ProofBatch0067 ProofBatch0030 ProofBatch0038 ProofBatch0039 ProofBatch0093 ProofBatch0092 ProofBatch0011 ProofBatch0077 ProofBatch0062 ProofBatch0007 ProofBatch0027 ProofBatch0081 ProofBatch0003 ProofBatch0097 ProofBatch0022 ProofBatch0095 ProofBatch0094 ProofBatch0060 ProofBatch0033 ProofBatch0028 ProofBatch0035 ProofBatch0069 ProofBatch0096 ProofBatch0061 ProofBatch0110 ProofBatch0041 ProofBatch0101 ProofBatch0091 ProofBatch0102 ProofBatch0078 ProofBatch0098 ProofBatch0099 ProofBatch0088 ProofBatch0087 ProofBatch0090 ProofBatch0019 ProofBatch0113 ProofBatch0020 ProofBatch0021 ProofBatch0107 ProofBatch0105 ProofBatch0085.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.

Module Qz2e80.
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
Import Qzd80 Qz12c Qzd Qz1c13 Qzb Qz96 Qzd6c Qzdee Qz1e Qz2ef Qz1d0 Qza0 Qz18b8 Qze00 Qzdf4 Qzf12 Qz17ba Qzd81 Qzf20 Qzf Qz819 Qza12 Qz848 Qz1a0 Qzd7b Qz89e Qz9b.
Import Qza01.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Definition packet_word {F}(s:state 64 F)bs tx msg fence first addr:=
exists owns b len,runtime_tables_owning s bs tx msg fence first owns /\
owns b len /\w2n msg+176<=w2n b /\contained_word b len addr.

(* Shared by relocated packets and older cache arrays on either side of the journal. *)
Definition journal_word {F}(s:state 64 F)bs tx log msg fence first addr:=
exists owns b len,runtime_tables_owning s bs tx msg fence first owns /\
owns b len /\(w2n msg+176<=w2n b \/
(w2n(block_key_address bs)+64<=w2n b /\segment_apart log journal_bytes b len)) /\
contained_word b len addr.

Lemma packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp stop log ->
journal_word s bs tx log msg fence first addr ->
journal_word t bs tx log msg fence first addr /\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W (owns & b & len & Rt & O & L & Cell).
pose proof(combine_runtime_regions s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists (fun p k=>owns p k \/message_table_regions bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+ exact(reserved_tables_across_journal s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After
(or_intror Reg) Bs Ts Dom Byte (fun a K A=>W a (or_introl K) A)).
+ exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & Gap & Fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold contained_word in Cell;apply W;[left;lia|].
destruct L as[L|(_ & [A|A])];lia.
Qed.

Lemma packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:
journal_word s bs tx log msg fence first addr ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
memory t addr=memory s addr.
Proof.
intros(owns & base & len & R & Own & Above & Cell) Member Field M T Body.
pose proof R as(hp & old & fresh & warm & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _ & Bounds).
destruct(row_binding_member s tx tx_rows fresh spec Tx Member)as(pre & row & post & Rows & Binding).
pose proof Binding as((_ & Actual) & _ & _).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready & Apart).
destruct(Bounds _ _ Own)as(Lo & Size & End).
destruct Body as[(key & value & K & V & Run)|Run].
- exact(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End
(proj1(apart_as_segments _ _)Apart _ _ Own)Cell).
- apply(runtime_delete_writes s t row hp ret Ready(proj1 M)T Run).
intros(x & k & Seg & C);pose proof(Apart _ _ x k Own Seg);unfold contained_word,segment_apart in *;lia.
Qed.

Lemma packet_jset {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(returning_jset_writer_frame root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) J Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & Te & Ke & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:heap_ptr_at en stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr
Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity) Domain Byte Frame Item)as(Next & Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
assert(Slot:gas_cell en tx(record_offset spec)=Word tab).
{ rewrite <-Field;unfold gas_cell;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(memory(state_frame t)addr=memory s addr);rewrite End.
exact(eq_trans (packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member Slot (path_mapped _ _ _ _ Map At) Te (or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval)))))) Keep).
Qed.

Lemma packet_jdel {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(runtime_jdel_prepares_table_delete_frame root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en & last & v & Seen & Eval & End & Live & Table & Key & Old & _ & hp & top & Ptr & Stop & Al & Span & Bs & Ts & Dom & Byte & Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(state_frame t)addr=memory s addr);rewrite End.
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr
Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next & Keep).
exact(eq_trans (packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member (eq_trans(Old _ (transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen) Table (or_intror Eval)) Keep).
Qed.
End Qz2e80.

Module Qz2e81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2e7a Qza0c Qz136 Qz89e Qze02.
Import Qzd80 Qz505 Qz1cdd Qz84d Qz12c Qzd Qz170a Qzb Qzfc9 Qz170d Qz1ab4 Qz1708 Qz1727 Qz96 Qz169f Qz1e Qze13 Qz2ef Qz169d Qz1257 Qz30f Qz1d0 Qza1 Qzd8d Qze66 Qzf12 Qz169b Qzdff Qzd81 Qzf Qz819 Qza12 Qzf8b Qz13c1 Qz1029 Qza01 Qz84f Qz848 Qz1a0 Qz112 Qzd7b Qz9b.
Import Qzf20 Qz1a70.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Definition word_mark_state {F}(s:state 64 F)(watch:word 64):=
exists hp bs q,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
gas_cell s bs 72=Word(table_address q) /\table_stride q=24 /\
(exists base len,88<=w2n base /\24<=len /\w2n base+len<=w2n hp /\
contained_word base len watch /\
table_outside_segment base len (table_address q) (array_keys(table_arrays_at q)) (array_nodes(table_arrays_at q))
(array_order(table_arrays_at q)) (array_capacity(table_arrays_at q)) (table_stride q)) /\
reusable_instance_ready s hp q.




Definition mark_word_owned {F}(s:state 64 F)bs tx msg fence first addr:=
exists owns base len,runtime_tables_owning s bs tx msg fence first owns /\
owns bs 80 /\owns base len /\contained_word base len addr.

Lemma root_mark_word {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
mark_word_owned s bs tx msg fence first (msg+n2w 32)%w.
Proof.
intros R;pose proof R as(hp & _ & _ & _ & _ & _ & _ & _ & _ & FM & MF & FH & _).
exists (message_table_regions bs pl rows n bo arr tx log builder fence first),fence,(w2n first-w2n fence).
split;[exact R|split;[left;left;left;auto|split;[right;auto|]]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma receipt_read_mark_after_tx_set {F}(s t:state 64 F)bs tx msg fence first tab key value ret addr:
mark_word_owned s bs tx msg fence first addr ->
gas_cell s tx 24=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
word_mark_state t addr /\memory t addr=memory s addr.
Proof.
intros (owns & firstB & sizeB & (hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds) & Block & Region & AtAddr)
Slot M T K V Run.
destruct(row_binding_member _ _ _ _ account_index_table Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _ & Str).
destruct(row_binding_member _ _ _ _ (Build_record_table 24 52 56 32) Tx ltac:(right;right;now left))
as(us & r & vs & Er & (_ & Cell) & _).
change(gas_cell s tx 24=Word(table_address r))in Cell;rewrite Cell in Slot;injection Slot as <-.
change(gas_cell s bs 72=Word(table_address q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:table_address r<>table_address q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite <-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready & Apart).
destruct(Items q Q)as((Low & Width & Wide & Rep) & Clear).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(Keys & stop & P & _ & Grow & Cap).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as Keep.
destruct(Bounds _ _ Region)as(LoB & SzB & EndB).
split.
2:{ exact(Keep firstB sizeB addr LoB SzB EndB (proj1(apart_as_segments _ _)Apart _ _ Region) AtAddr). }
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite (Keys _ (or_introl eq_refl : List.In(strlit "bs")setter_layout_keys));exact Bs|].
split.
- destruct(Bounds _ _ Block)as(A & B & C).
unfold gas_cell in *;rewrite(Keep bs 80 _ A B C (proj1(apart_as_segments _ _)Apart bs 80 Block));[exact Field|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split].
{ exists firstB,sizeB;split;[exact LoB|split;[exact SzB|split;[lia|exact(conj AtAddr (proj1(apart_as_segments _ _)Clear _ _ Region))]]]. }
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(reusable_contents_frame s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Low Wide base len Seg)as(L & Len & Top).
exact(Keep base len cell L Len Top(proj1(apart_as_segments _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.

Local Example receipt_mark_shapes:sget(Qz1257.params(strlit "htab_set"))(strlit "key")=Some One /\
sget(Qz1257.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.

Lemma receipt_read_mark_transfer {F} {watch:word 64}(s t:state 64 F):
word_mark_state s watch ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->word_mark_state t watch.
Proof.
intros(hp & bs & q & H & L & B & G & Str & Region & Low & Width & Wide & Rep) Mem Gl D End.
exists hp,bs,q;unfold heap_ptr_at,gas_cell in *;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|split;[exact Region|]]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame s t hp hp _ _ _ 3 _ Rep (N.le_refl _) Width Str D End _).
intros;now rewrite Mem.
Qed.

Lemma tx_mark_word {F}(x z:state 64 F)bs tx msg fence first addr:
mapped x ->mark_word_owned x bs tx msg fence first addr ->
evaluate(gs_head_set,x)=(None,z) ->word_mark_state z addr /\memory z addr=memory x addr.
Proof.
intros M R Run.
pose proof R as(owns & base & len & RT & Block & Region & Cell).
pose proof RT as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(call_none _ _ x z Run)as(b & ls & rt & v & y & En & Body & ->).
destruct(hrow_entry x _ (strlit "ts") tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab & T & Slot).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1727.hset_lookup)as ->.
pose proof(Qz13c1.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
destruct(So _ _ (proj1 receipt_mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ (proj2 receipt_mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
set(en:=set_locals ls(dec_clock x)).
assert(Re:mark_word_owned en bs tx msg fence first addr).
{ exists owns,base,len;exact(conj(preserve_reservations_frame x en bs tx msg fence first eq_refl owns RT)
(conj Block(conj Region Cell))). }
destruct(receipt_read_mark_after_tx_set en y bs tx msg fence first tab key value v addr
Re Slot M T K V Body)as(State & Keep).
split;[exact(receipt_read_mark_transfer y (set_locals(locals x)y) State eq_refl eq_refl eq_refl eq_refl)|exact Keep].
Qed.

Lemma pre_state_mark_word {F} {watch:word 64}(x z:state 64 F) v:
mapped x ->word_mark_state x watch ->
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->
memory z watch=memory x watch.
Proof.
intros M (hp & bs & q & H & L & Bs & Cell & Str & (base & len & Lo & Sz & Top & Own & Clear) & Ready) Run.
cbn[function_body guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Mark & End).
rewrite(proj1(ret_const _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b & ls & rt & rv & y & En & Body & ->).
destruct(hrow_entry x _ (strlit "bs") bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab & T & Slot).
rewrite Cell in Slot;injection Slot as <-.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1727.hset_lookup)as ->.
pose proof(Qz13c1.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
destruct(So _ _ (proj1 receipt_mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ (proj2 receipt_mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
destruct Ready as(Low & Width & Wide & Rep).
assert(R:reusable_instance_ready (set_locals ls(dec_clock x)) hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame x (set_locals ls(dec_clock x)) hp hp _ _ _ 3 _ Rep (N.le_refl _) Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(reusable_set_segment (set_locals ls(dec_clock x)) y hp q key value rv R H L M T K V Body base len _ Lo Sz Top Clear Own).
Qed.




Lemma receipt_reader_mark_step {F} {watch:word 64}(x y:state 64 F) p:
code x=guest_table ->word_mark_state x watch ->read_only(arithmetic_reader 8)p=true ->
evaluate(p,x)=(None,y) ->code y=guest_table /\word_mark_state y watch.
Proof.
intros C Ready Check Run.
pose proof(read_only_sound _ (arithmetic_reader_sound 8) p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(receipt_read_mark_transfer x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma assigned_receipt_reader_mark_step {F} {watch:word 64}(x y:state 64 F) dst args:
code x=guest_table ->word_mark_state x watch ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->
code y=guest_table /\word_mark_state y watch.
Proof.
intros C Ready Run.
destruct(assignment_call _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & A & L & E & ->).
rewrite C in L.
pose proof(arithmetic_reader_sound 8 (strlit "stor_lookup") ltac:(vm_compute;reflexivity) vs pc ls sh L
(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(receipt_read_mark_transfer x (set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma suffix_mark_word {F}(u y:state 64 F)addr p args:
code u=guest_table ->word_mark_state u addr ->
lreach read_storage_suffix u p y ->calls_here p(strlit "record_pre_state_read")args ->
word_mark_state y addr.
Proof.
intros Cu U L Here;cbn[read_storage_suffix read_storage_body function_body guestFn_get_storage body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Body2 & _ & _ & L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(Qz170d.reader_entry u z2 (strlit "stor_lookup") _ _ _ _ _ Cu ltac:(vm_compute;reflexivity) En2 Body2)as(Me & Gl & D & B & C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(receipt_read_mark_transfer u x2 U Me Gl D B)as U2.
change(code x2=guest_table)in C.
do 3 (apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(next & Run & L)]];
[rewrite E0 in Here;contradiction|exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity|
match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(assigned_receipt_reader_mark_step _ _ _ _ C U2 Run)as(C' & U') |evaluate(?prog,_)=_=>destruct(receipt_reader_mark_step _ _ prog C U2 ltac:(vm_compute;reflexivity) Run)as(C' & U')end;
clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(seq_head_call _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> & _).
exact U2.
Qed.
End Qz2e81.

Module Qz2e82.
Import Qzd80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1cd9 Qz170b Qz1029 Qz30f Qz95a Qz959 Qz483 Qza01 Qz84f Qze13 Qz1257 Qz1d0 Qzd Qz1e Qzd81 Qz848 Qzf Qzd6c.
Import Qz24a0 Qzf20 Qz1a70 Qz2e80 Qz819 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import Qz1cda Qz1727 Qzc7 Qz12ce Qz8a.
Import ListNotations.


Import Qz1cdb Qz2ef Qz1587 Qz1705 Qz1b8 Qz9b Qze66 Qz169f Qz13c1 Qz170f Qz170d Qz136 Qzf1f Qzd77.


Import Qza1 Qz1cdc Qz1bbb Qz785 Qz1248 Qz505 Qz487 Qz1e3 Qz258 Qz3bb.

Import Qz2e81 Qz1cdd Qz1da2 Qz12c Qz170a Qza0 Qz96 Qzdff Qz1726.
Definition world_read_word {F}(s:state 64 F)(watch:word 64):=
forall site x args b ls rt z v,
lreach read_storage_body s site x ->calls_here site(strlit "ws_get_storage")args ->
Qz1d0.entry_call x(strlit "ws_get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
memory z watch=memory x watch.
Definition world_read_recipient {F}(s:state 64 F)(msg:word 64):=world_read_word s (msg+n2w 32)%w.


Lemma storage_suffix_word {F}(s mid last:state 64 F) watch ret:
mapped s ->word_mark_state mid watch ->
world_read_word s watch ->lreach read_storage_body s read_storage_suffix mid ->
evaluate(read_storage_suffix,mid)=(Some(panSem.Return ret),last) ->
memory last watch=memory mid watch.
Proof.
intros M State World Reach Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Reach))as Mm.
set(P:=fun x:state 64 F=>memory x watch=memory mid watch).
assert(Same:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y D _ _ H;unfold P;rewrite(f_equal fst D:memory y=memory x);exact H. }
refine(checked_lexical_exit read_storage_suffix mid P Same storage_read_allow _ Mm storage_read_checked
_ last eq_refl Run Logic.I).
intros site f args Allowed Here x b ls rt r z At H En Body Flow.
assert(Full:lreach read_storage_body s site x).
{ clear -Reach At;induction At;[exact Reach|eapply lrs;eassumption]. }
pose proof(lreach_code _ _ _ _ (proj1 M)Full)as C.
unfold storage_read_allow in Allowed.
assert(Cases:arithmetic_reader 8 f=true \/storage_reader_writer f).
{ apply orb_true_iff in Allowed as[A|A];[apply orb_true_iff in A as[A|A];[now left|right;left]|right;right];now apply bool_decide_spec in A. }
unfold P in H|-*;rewrite <-H.
destruct Cases as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- assert(Quiet:evm_quiet_fn f=true)by(destruct Writer as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Writer as[->| ->];[|exact(World site x args b ls rt z v Full Here En Body)].
pose proof(suffix_mark_word mid x watch site args (proj1 Mm) State At Here)as Q.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Full))as Mx.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En Fn)as ->.
exact(pre_state_mark_word (set_locals ls(dec_clock x))z v Mx
(receipt_read_mark_transfer x (set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body).
Qed.

Theorem storage_read_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n(block_key_address bs)+52<=w2n watch ->
(forall x,runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
globals x=globals s ->memaddrs x=memaddrs s ->be x=be s ->
unchanged_around_bytes s x (w2n(block_key_address bs))52 ->mark_word_owned x bs tx msg fence first watch) ->
world_read_word s watch ->
evaluate(read_storage_body,s)=(Some(panSem.Return ret),t) ->
memory t watch=memory s watch.
Proof.
intros M R Sk Order Above Arm World Run.
pose proof R as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt hp);lia).
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return _ s s t _ _ _ _ _ ret (lr0 _ _) Run)
as(b & ls & rt & v & z & last & En & Body & L & Post & ->).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En skc_lookup)as ->.
pose proof(rt_same s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(returning_storage_key_keeps_runtime_tables (set_locals ls(dec_clock s)) z bs pl rows n bo arr tx log builder msg fence first v
(proj1 M) Sk Order Rc Body)as Rz.
destruct(storage_key_range (set_locals ls(dec_clock s)) z _ v (proj1 M) Sk Fit Body)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in *.
pose proof(rt_same z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(mapped_preserved _ _ _ _ Body M).
destruct(seq_call_ret _ _ _ _ _ _ Post)as(mid & Mark & End).
destruct(tx_mark_word x mid bs tx msg fence first watch Mx (Arm x Rx G D B Words) Mark)as(State & Keep).
refine(eq_trans(storage_suffix_word s mid last watch ret M State World
(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))End)(eq_trans Keep _)).
exact(Words watch(or_intror Above)).
Qed.

Theorem storage_read_recipient {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
world_read_recipient s msg ->
evaluate(read_storage_body,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros M R Sk Order World Run.
pose proof R as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first (msg+n2w 32)%w ret
M R Sk Order _ _ World Run).
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct Order;lia.
- intros x Rx _ _ _ _;exact(root_mark_word x _ _ _ _ _ _ _ _ _ _ _ _ Rx).
Qed.

Theorem storage_read_packet_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
216<=w2n bs ->packet_word s bs tx msg fence first watch ->
world_read_word s watch ->evaluate(read_storage_body,s)=(Some(panSem.Return ret),t) ->
memory t watch=memory s watch.
Proof.
intros M R Sk Order Floor (owns & base & len & RT & Own & High & Cell) World Run.
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first watch ret M R Sk Order _ _ World Run).
- destruct R as(hp & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
destruct Order;unfold contained_word in Cell;lia.
- intros x Rx G D B W.
pose proof(buffer_reservations s x (n2w 88) bs pl rows n bo arr tx log builder msg fence first R
(N.le_refl 88) Floor Order G D B (fun p _ _ H=>W p H) owns RT)as RTx.
set(base_regions:=message_table_regions bs pl rows n bo arr tx log builder fence first).
exists (fun p n=>base_regions p n \/owns p n),base,len.
split;[exact(join_reservations x bs tx msg fence first base_regions owns Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
Qed.
End Qz2e82.

Module Qz2e83.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.

Import Qzd Qz257 Qz248 Qz200 Qz342 Qz9af Qz1719 Qzeba Qz9b0 Qz1314 Qz8a6 Qz9f8 Qz7ca Qzc76 Qz1dd Qz1d0 Qz130e Qzc8c Qz1e3 Qz8a5 Qzf Qz15 Qz9c3 Qz18e7 Qz1a0 Qz9b Qzebc Qzc46 Qzaff.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).
Theorem dispatch_nibble_origin input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Root Later.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _
(path_code _ _ C _ _ Visit) Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Visit).
Qed.
Local Example witness_decode_keeps_cache_pointer_sr:
keeps_key(strlit "ws")outside_state_init root_read=true.
Proof. vm_compute;reflexivity. Qed.

Theorem dispatch_root_cache input ctxt s0 k sys en last lower hp base ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys root_read en ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
heap_ptr_at en base ->w2n hp<=w2n base<=w2n heap_limit ->
witness_cache_after_workspaces start ws ->witness_storage_cache en hp ws item ->
evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists stop,heap_ptr_at last stop /\ w2n base<=w2n stop<=w2n heap_limit /\ witness_storage_cache last stop ws item /\
(forall lo hi,protected_witness_forest en ws hp lo hi ->protected_witness_forest last ws hp lo hi) /\
witness_older_frame start en last hp.
Proof.
intros D start Sys Visit Prior Saved H (Fit & Max) Workspace Cache Run Time.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(path_code _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge & _ & _ & (nib & Startup & Room)).
assert(Ptr:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(dispatch_nibble_origin input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(returning_marked_heap_floor root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl
(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop & Stop & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (root_read,en) Ce
witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:witness_older_frame start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr (Front & Below & (saved_nib & Binding & Old)).
rewrite Startup in Binding;injection Binding as <-.
apply(witness_word_kept_sr en last addr ret Ce);[|exact Run].
exact(initialized_witness_word_sr input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia) Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(witness_cache_word_frame en last hp stop ws item Cache ltac:(lia) Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(protected_witness_forest_frame en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qz2e83.

Module Qz2e84.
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
Import Qz1f08 Qz1f06 Qzd Qz192 Qz2e83 Qz248 Qz45e Qz200 Qz26 Qz459 Qz1e Qz2ef Qz7ca Qz13ec Qz1dd Qz7d9 Qz1d0 Qza14 Qz130e Qza0 Qz1e3 Qzf Qz15 Qz1f07 Qz13ed Qz1675 Qz1da0 Qz1a0 Qz9b Qzc46.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma entries_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

Local Lemma storage_get_binding:after_storage_mark=
DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.

(* Entries: from the read-mark state, the witness storage cache instance reaches every
   ws_storage_trie entry unchanged, with the heap pointer there. *)
Theorem dispatch_cache_entries input ctxt s0 k sys before cache h lower ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark before ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->
heap_ptr_at before h ->w2n h<=w2n heap_limit ->witness_storage_cache before h ws item ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->
reached after_storage_mark before cache_body cache ->
exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & e & No & _)];[discriminate Bad|inversion No]. }
match goal with Enter:Qz1d0.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs & _ & Lookup & _) end.
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in * end.
assert(C1:code en1=guest_table)by exact Cb.
unfold cache_reader_body in Tail,R1;cbn[function_body guestFn_ws_get_storage body]in Tail,R1.
(* the ws_storage_root_of binding *)
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p1 & u1 & E1 & T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T1);
first[exact C1|match goal with Enter:Qz1d0.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A) end]].
match goal with
| Enter:Qz1d0.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in *;set(z0:=y)in *
end.
pose proof Enter1 as(vs1 & _ & Look1 & _).
assert(RootDecl:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_ && _)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite <-Eb in RootRun;change(evaluate(function_body guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))
before(function_body guestFn_ws_storage_root_of)e0).
{ rewrite <-Eb in Enter1;refine(reached_trans _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite <-storage_get_binding in R2.
destruct(dispatch_root_cache input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(reached_trans _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(witness_cache_frame_eq before e0 h ws item eq_refl WC)RootRun Clock)as(stop & Hz & Bz & Wz & _).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in * end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=guest_table)by exact(proj1(mapped_preserved _ _ _ _ RootRun Me0)).
(* the memeq binding *)
destruct(reach_first _ _ _ _ T1)as[(Bad & _)|(p2 & v2 & E2 & T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T2);
first[exact Cu1|match goal with Enter:Qz1d0.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A) end]].
match goal with
| Enter:Qz1d0.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in *;set(z2:=y)in *
end.
pose proof Enter2 as(vs2 & _ & Look2 & _).
assert(EqDecl:exists ps sh,FLOOKUP guest_table(strlit "memeq")=Some(ps,(function_body guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps & sh & EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite <-Eb2 in EqRun.
assert(EqFr:state_frame z2=state_frame e1)by exact(comparison_preserves_frame e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in * end.
assert(Cu2:code u2=guest_table).
{ change(code(state_frame u2)=guest_table);change(code(state_frame z2)=guest_table);rewrite EqFr;exact Cu1. }
(* the empty-root test *)
destruct(reach_first _ _ _ _ T2)as[(Bad & _)|(p3 & v3 & E3 & T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(skipped_return_state _ _ _ _ Skip)as Same;subst w end.
(* the ws_storage_trie binding *)
destruct(reach_first _ _ _ _ T3)as[(Bad & _)|(p4 & v4 & E4 & T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T4);
first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:Qz1d0.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A) end]].
match goal with Enter:Qz1d0.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4 & _ & Look4 & _).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_ && _)%bool in Look4;[injection Look4 as <- _ _|discriminate Look4].
assert(Fr:forall x,state_frame x=state_frame u2 ->state_frame x=state_frame z0).
{ intros x Ex;rewrite Ex;change(state_frame z2=state_frame z0);rewrite EqFr;reflexivity. }
destruct(reach_first _ _ _ _ T4)as[(_ & <-)|(p5 & v5 & E5 & T5)].
- lazymatch goal with|-exists _,heap_ptr_at ?c _ /\_=>
assert(F0:state_frame c=state_frame z0)by(apply Fr;reflexivity);
exists stop;split;[change(heap_ptr_at(state_frame c)stop);rewrite F0;exact Hz|exact(witness_cache_frame_eq z0 c stop ws item F0 Wz)] end.
- exfalso;unfold cache_body in E5;cbn[function_body guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(no_cache_reach _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.

Theorem dispatch_cache_from_mark input ctxt s0 k sys h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->reached Qz15.entry_call start main sys ->
reached main sys(function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
sload_before_world start h -> cache_at_sload h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(sload_cache_origin h en (path_code _ _ (proj1 M) _ _(reached_trans _ _ _ _ _ _ Sys At)) Cache)
as(x & Mark & Tail).
destruct(Before x Mark)as(hp & ws & item & Heap & Limit & Work & Ready).
pose proof(reached_trans _ _ _ _ _ _ At Mark)as Site.
destruct(dispatch_cache_entries input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))Tail)as(next & H & R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End Qz2e84.

Module Qz2e85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzffb Qz1468 Qzd Qz257 Qz1674 Qz2e84 Qz45f Qz45e Qz200 Qz26 Qz3c6 Qz993 Qz1e Qz9f8 Qz2ef Qz7ca Qz13ec Qz1dd Qz7d9 Qz1d0 Qz130e Qzf12 Qz1e3 Qz8a5 Qzf Qz819 Qza12 Qz15 Qz1462 Qz1467 Qz146a Qz1da0 Qz1461 Qz1466 Qz7d2 Qz7db Qz1a0 Qz9b Qzc46 Qzaff.
Import Qz7b2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=after_storage_mark.
Local Abbreviation setter:=(function_body guestFn_htab_set).

Local Example suffix_keeps_nibble : keeps_key nibble_key after_mpt_calls body=true.
Proof. vm_compute; reflexivity. Qed.
Theorem dispatch_storage_word input ctxt s0 k sys s entry t rv nib cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
heap_ptr_at s cap ->w2n cap<=w2n heap_limit ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n sponge_frontier<=w2n a ->w2n nib+64<=w2n a ->
(exists b n,regions b n /\contained_word b n a /\88<=w2n b /\24<=n /\w2n b+n<=w2n cap) ->
storage_cache_sites s regions ->reached body s cache_reader_body entry ->
evaluate(cache_reader_body,entry)=(Some(panSem.Return rv),t) ->lower<=clock(snd(evaluate(body,s))) ->
memory t a=memory entry a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low (b & n & Region & Cell & BL & Size & Top) Sites Enter Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C;pose proof Cell as [Lo End].
refine(checked_returning_heap_frame body s (word_points_to a(memory entry a)) index_query_leaf 14 cache_reader_body C _ ltac:(vm_compute;reflexivity) entry t rv Enter Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory entry a);change(memory en a=memory entry a)in Earlier;rewrite <-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(reached_exit_clock _ _ _ _ Here)as Time.
unfold index_query_leaf in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(storage_cache_setter_source s en C Here)as(cache & tab & key & value & Origin & Read & T & K & V).
destruct(Sites cache en tab Origin Read Here T)as(hp & row & Ptr & <- & Ready & Sep).
destruct(observed_output_floor table_set_entry_observer body s en setter (w2n cap) setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi))) Here eq_refl)as(h & Bound & Grow & Limit).
rewrite Ptr in Bound;injection Bound as <-.
exact(reusable_set_segment en z hp row key value val Ready Ptr Limit (path_mapped _ _ _ _ M All) T K V Done b n a BL Size ltac:(lia) (proj1(apart_as_segments _ _)Sep b n Region) Cell).
- lookup_merge_table_body Look (function_body guestFn_decode_account_from_leaf).
exact(storage_account_decoder_word start s en z cap a lower val M Base Root U P (installed_root_constants _ _ _ k D) H Hi ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(storage_trie_word en z nib a val (path_code _ _ C _ _ Here) K Low Done).
- lookup_merge_table_body Look (function_body guestFn_keccak256).
exact(storage_witness_hash_word start s en z cap a val M Base Root H Hi ltac:(lia) ltac:(lia) Here Done).
- lookup_merge_table_body Look (function_body guestFn_decode_witness_to_mpt).
exact(storage_witness_decoder_word start s en z cap a lower val M Base Root U P H Hi ltac:(lia) ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_rlp_validate_items).
exact(storage_validator_word start en z a lower val M Base All U P ltac:(lia) ltac:(lia) Done).
Qed.

Theorem dispatch_cache_owned input ctxt s0 k sys s hp ws item lower X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->witness_cache_after_workspaces start ws ->
witness_storage_cache s hp ws item ->apart_from X item ->
lower<=clock(snd(evaluate(after_storage_mark,s))) ->storage_cache_sites s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(initialized_decoder_cache_sites start s X lower M (declaration_base _ _ _ D) U Pair Root Cut(path_mapped _ _ _ _ M Root) _).
intros cache Path.
destruct(dispatch_cache_entries input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h & P & C).
exists ws,(table_address item);split;[pose proof(proj1 Work);change(w2n sponge_frontier)with 2701132496 in *;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End Qz2e85.

Module Qz2e86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f09 Qz1cdd Qz2e83 Qz125c Qz1708 Qz45e Qz200 Qz96 Qz169f Qz7ca Qz13ec Qz1dd Qz30f Qz1d0 Qza14 Qz130e Qz2e82 Qz2e85 Qz1e3 Qzf Qz819 Qza12 Qz1029 Qz15 Qz1da0 Qz1a0 Qz9b Qzc46.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Local Example world_unique:List.filter world_mark(subs read_storage_body)=[after_storage_mark].
Proof. vm_compute;reflexivity. Qed.

Definition recipient_region(msg b:word 64)(n:N):=b=msg /\n=176.
Definition recipient_cache {F}(start s:state 64 F)(msg:word 64):=
exists ws item hp,witness_cache_after_workspaces start ws /\
heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\witness_storage_cache s hp ws item /\
w2n ws<=w2n msg /\w2n msg+176<=w2n hp /\apart_from(recipient_region msg)item.

Import Qz12c Qz1cdb Qz1dbf.

Definition watched_region(base:word 64)(len:N)(b:word 64)(n:N):=b=base /\n=len.
Definition watched_cache {F}(start s:state 64 F)base len watch:=
contained_word base len watch /\24<=len /\
exists ws item hp,witness_cache_after_workspaces start ws /\
heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\witness_storage_cache s hp ws item /\
w2n ws<=w2n base /\w2n base+len<=w2n hp /\apart_from(watched_region base len)item.

Lemma watched_recipient {F}(start x:state 64 F) msg:recipient_cache start x msg ->
watched_cache start x msg 176 (msg+n2w 32)%w.
Proof.
intros R;split;[|split;[lia|exact R]].
destruct R as(ws & item & hp & _ & _ & _ & _ & _ & Top & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark x ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->watched_cache start x base len watch ->
Qz1d0.entry_call x(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")] b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
memory z watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache En Run.
pose proof(path_code Qz15.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Sys Here))as C.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached after_storage_mark x cache_reader_body(set_locals ls(dec_clock x))).
{
eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact En]. }
destruct Cache as(Cell & Size & ws & item & hp & Work & H & Hi & Ready & Lo & Top & Apart).
pose proof Work as(Floor & _ & _ & nib & K & Nk).
pose proof(dispatch_nibble_origin input ctxt s0 k sys _ _ D Sys Here)as Key.
assert(Time:lower<=clock(snd(evaluate(after_storage_mark,x))))by exact(N.le_trans _ _ _ Cut (reached_return_time _ _ _ _ Here)).
pose proof(w2n_lt hp)as Bound.
pose proof Cell as [A B].
refine(dispatch_storage_word input ctxt s0 k sys x (set_locals ls(dec_clock x)) z v nib hp watch lower (watched_region base len)
D Sys Here U P H Hi (eq_trans Key K) ltac:(lia) ltac:(lia) _ _ Enter Run Time).
- exists base,len;change(w2n sponge_frontier)with 2701132496 in Floor.
split;[split;reflexivity|];split;[exact Cell|];split;[lia|exact(conj Size Top)].
- exact(dispatch_cache_owned input ctxt s0 k sys x hp ws item lower _ D Sys Here U P H Hi Work Ready Apart Time).
Qed.




Theorem dispatch_cache_suffix input ctxt s0 k lower sys x base len watch t val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark x ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->watched_cache start x base len watch ->
evaluate(after_storage_mark,x)=(Some(panSem.Return val),t) ->
memory t watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")
[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))),x)=(Some(panSem.Return val),t))in Run.
destruct(lexical_binding_return _ x x t _ _ _ _ _ val (lr0 _ _) Run)
as(b & ls & rt & v & z & last & En & Body & _ & End & ->).
change(memory last watch=memory x watch).
rewrite(proj2(ret_var _ _ _ _ End)).
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut Cache En Body).
Qed.

Theorem dispatch_world_word input ctxt s0 k lower sys s base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
(forall x,lreach read_storage_body s after_storage_mark x ->watched_cache start x base len watch) ->
world_read_word s watch.
Proof.
intros D start Sys At U P Cut Cache p x args b ls rt z v L Call En Run.
assert(Site:p=after_storage_mark).
{ assert(In:List.In p(List.filter world_mark(subs read_storage_body))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ L)|].
unfold world_mark;destruct p;cbn[calls_here is_call_to]in Call|-*;try contradiction;
destruct Call as[-> _];apply bool_decide_spec;reflexivity. }
rewrite world_unique in In;destruct In as[<-|[]];reflexivity. }
subst p.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Here.
destruct Call as(_ & Eq);subst args.
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut (Cache x L) En Run).
Qed.
Theorem dispatch_world_recipient input ctxt s0 k lower sys s msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
(forall x,lreach read_storage_body s after_storage_mark x ->recipient_cache start x msg) ->
world_read_recipient s msg.
Proof.
intros D start Sys At U P Cut Cache.
exact(dispatch_world_word input ctxt s0 k lower sys s msg 176 (msg+n2w 32)%w D Sys At U P Cut
(fun x L=>watched_recipient _ _ _ (Cache x L))).
Qed.
End Qz2e86.

Module Qz2e87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5d7 Qzd Qz248 Qz5d5 Qz5d8 Qz633 Qz13ec Qz30f Qz1d0 Qzf Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import SourceSemantics Parameters.
Import list.
Import Qz2122 Qz1cdd Qz1cdf Qz1cde Qz1cd5 Qz2e82 Qz2e86 Qz200 Qz7ca Qz15 Qz130e Qza12 Qze13 Qz84f Qza01 Qz12c Qz1e Qz26 Qz2ef Qz1e3 Qz1029 Qzd81 Qz1210.
Import ListNotations.

Theorem current_witness_floor {F}(s en:state 64 F)hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
reached read_storage_body s after_storage_mark en ->
exists top,heap_ptr_at en top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C H Lim At.
assert(Check:excludes_site mem_init_mark after_memory_init read_storage_body=true)by(vm_compute;reflexivity).
refine(runtime_heap_floor read_storage_body s (w2n hp) C _ witness_read_mark witness_read_excluded
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) _ _ At eq_refl).
intros p u args R Here.
pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ C Check R)as Absent.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.

Import Qz819 Qz2e80 Qzf20 Qz96.
Import lemmas.
Theorem current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n base ->apart_from(watched_region base len)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
contained_word base len watch ->24<=len ->(forall hp,heap_ptr_at c hp ->w2n base+len<=w2n hp) ->
world_read_word c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Cell SizeB Fit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & Key & _ & hp & o & f & w & R & _).
refine(dispatch_world_word input ctxt s0 k lower sys c base len watch D Sys At U P Cut _).
intros y Inside.
destruct(cache_at_world_call c y ws item bs pl rows n bo arr tx log builder msg fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] M Key
(cache_prefix_reads c ws item kb bs pl rows n bo arr tx log builder msg fence first Cache) Sk Order Inside (conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Ready).
destruct R as(H & _ & Lim & _ & _ & _ & Size & First & _).
destruct(current_witness_floor c y hp (proj1 M) H Lim (lreach_reached _ _ _ _ Inside))as(top & Ptr & Grow & Max).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
specialize(Fit hp H).
split;[exact Cell|split;[exact SizeB|]].
exists ws,item,top;refine(conj Work(conj Ptr(conj Max(conj Ready(conj Low(conj _ Sep))))));lia.
Qed.

Theorem current_recipient input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->apart_from(recipient_region msg)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
gas_cell t msg 32=gas_cell c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & Key & _ & hp & o & f & w & R & _).
refine(storage_read_recipient c t bs pl rows n bo arr tx log builder msg fence first v
M (ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R)))) Sk Order _ Run).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
msg 176 (msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache Sk Order _ ltac:(lia) _).
- destruct R as(_ & _ & _ & _ & _ & _ & Size & First & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr & _ & _ & _ & _ & _ & Size & First & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;lia.
Qed.

Theorem current_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n base ->apart_from(watched_region base len)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
216<=w2n bs ->runtime_tables_owning c bs tx msg fence first X ->
X base len ->w2n msg+176<=w2n base ->contained_word base len watch ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & _ & _ & hp & o & f & w & R & _).
refine(storage_read_packet_word c t bs pl rows n bo arr tx log builder msg fence first watch v M
(ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R)))) Sk Order Floor _ _ Run).
- exists X,base,len;exact(conj RT(conj Own(conj High Cell))).
- destruct RT as(top & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Own)as(_ & Size & End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact End.
Qed.
End Qz2e87.

Module Qz2e88.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd80 Qz1f0e Qz1cdf Qz20f8 Qz1f3e Qz84d Qz12c Qzd Qzb Qz200 Qz96 Qz26 Qz1e Qz1abf Qz1ac1 Qz2ef Qz7ca Qz1d0 Qz130e Qz2e81 Qz2e86 Qz1e3 Qzd81 Qzf Qz819 Qza12 Qz15 Qz1a0 Qzd7b.
Import Qz24aa Qz24ab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import SourceSemantics.
Import Qz1a70 Qzc8c.
Lemma word_mark_runtime {F}(s:state 64 F)bs tx msg fence first watch:
mark_word_owned s bs tx msg fence first watch ->word_mark_state s watch.
Proof.
intros(X & base & len & RT & _ & Own & Cell).
destruct RT as(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds).
destruct(row_binding_member _ _ _ _ account_index_table Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _ & Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready & Clear).
exists hp,bs,q;refine(conj H(conj Lim(conj Bs(conj Field(conj Str(conj _ Ready)))))).
destruct(Bounds _ _ Own)as(A & B & C).
exists base,len;exact(conj A(conj B(conj C(conj Cell(proj1(apart_as_segments _ _)Clear _ _ Own))))).
Qed.

Theorem original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n base ->apart_from(watched_region base len)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
mark_word_owned c bs tx msg fence first watch ->
contained_word base len watch ->24<=len ->(forall hp,heap_ptr_at c hp ->w2n base+len<=w2n hp) ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
evaluate(function_body guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Own Cell Width Fit Key Addr Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(original_read_split _ c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- now rewrite(f_equal (@memory 64 _) Frame:memory t=memory c).
- pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as Cm.
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cm (readable_block_frame c mark bs addr Entry Key) Mk K Write)as Ck.
destruct Cm as(_ & _ & _ & hm & o & f & w & R & _).
assert(OwnM:mark_word_owned mark bs tx msg fence first watch).
{ destruct Own as(X & b & n0 & RT & Block & Region & Part).
exists X,b,n0;exact(conj(preserve_reservations_frame c mark _ _ _ _ _ Entry X RT)(conj Block(conj Region Part))). }
pose proof(pre_state_mark_word mark marked value Mk
(word_mark_runtime mark bs tx msg fence first watch OwnM) Write)as Keep.
pose proof R as(Ptr & _ & Max & _).
assert(Hc:heap_ptr_at c hm).
{ unfold heap_ptr_at in Ptr;rewrite(f_equal (@globals 64 _) Entry:globals mark=globals c)in Ptr;exact Ptr. }
specialize(Fit hm Hc).
destruct(returning_marked_heap_floor (function_body guestFn_record_pre_state_read) mark marked(w2n hm)value
(proj1 Mk) eq_refl eq_refl eq_refl (ex_intro _ hm(conj Ptr(conj(N.le_refl _)Max))) Write)as(mid & Hp & Span).
destruct(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)
as((hp & H & _ & Lim & _ & WC) & _ & _ & top & _ & _ & _ & (H1 & _ & _ & _ & _ & _ & Size & End & _) & _).
unfold heap_ptr_at in H,H1;rewrite H in H1;injection H1 as <-.
assert(EqTop:hp=mid).
{ unfold heap_ptr_at in H;rewrite(f_equal (@globals 64 _) Next:globals before=globals marked)in H.
rewrite H in Hp;now injection Hp. }
assert(Cb:watched_cache start before base len watch).
{ subst mid;split;[exact Cell|split;[exact Width|]]. exists ws,item,hp;refine(conj Work(conj H(conj Lim(conj WC(conj Low(conj _ Sep))))));lia. }
pose proof(dispatch_cache_suffix input ctxt s0 k lower sys before base len watch done_ v D Sys
(reached_trans _ _ _ _ _ _ At AtWitness) U P Cut Cb Read)as Last.
rewrite(f_equal memory Exit:memory t=memory done_),Last,
(f_equal memory Next:memory before=memory marked),Keep,(f_equal memory Entry:memory mark=memory c);reflexivity.
Qed.

Theorem original_recipient input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->apart_from(recipient_region msg)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
evaluate(function_body guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->
gas_cell t msg 32=gas_cell c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Key Addr Run.
pose proof Cache as(Live & Kg & Kg2 & hp & o & f & w & R & Ap).
assert(Rt:runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first).
{ exists hp,o,f,w;exact R. }
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb msg 176 (msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache
(root_mark_word c _ _ _ _ _ _ _ _ _ _ _ _ Rt) _ ltac:(lia) _ Key Addr Run).
- destruct R as(_ & _ & _ & _ & _ & _ & Size & First & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr & _ & _ & _ & _ & _ & Size & First & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;lia.
Qed.

Import Qzf20.
Theorem original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n base ->apart_from(watched_region base len)item ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning c bs tx msg fence first X ->X base len ->contained_word base len watch ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
evaluate(function_body guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run.
pose proof Cache as(_ & _ & _ & hp & o & f & w & R & _).
pose proof RT as(top & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Own)as(_ & Size & End).
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch D Sys At U P Cut Work Low Sep Cache _ Cell Size _ Key Addr Run).
- set(Y:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(B:runtime_tables_owning c bs tx msg fence first Y)by(exists hp,o,f,w;exact R).
exists (fun p n=>Y p n \/X p n),base,len.
split;[exact(join_reservations c bs tx msg fence first Y X B RT)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact End.
Qed.
End Qz2e88.

Module Qz2e89.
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
Import SourceSemantics.

Import Base.
Import Qzeec Qz505 Qz2e3 Qz1c51 Qzdaa Qz1bd7 Qze14 Qz1cc8 Qz136 Qz24e Qz1c2d Qz1cc0 Qz487 Qz1974 Qz1f42 Qz1f41 Qz1f44 Qz1f40 Qz1d1 Qz1c2f Qz1e Qz2ef Qz30f Qz1d0 Qza0 Qza1 Qz1248 Qzf Qz1029 Qz1c54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition create_direct (writers:funname->bool) f:=stack_effect f ||bool_decide(f=strlit "u256_lt") ||
bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "credit_state_gas_refund") ||writers f.
Definition create_checked writers:=checked_extra_effects gc_store(create_direct writers).
Definition create_reads f:=bool_decide(f=strlit "warm_address") ||bool_decide(f=strlit "is_account_alive") ||
bool_decide(f=strlit "account_deployable").
Definition create_get f:=bool_decide(f=strlit "get_account").
Definition create_inc f:=bool_decide(f=strlit "increment_nonce").
Example create_segments:
create_checked create_get(before_mark gc_m1 gc_body)=true /\
create_checked (fun _=>false)gc_rej1=true /\
create_checked create_reads(before_mark gc_m2 gc_rest1)=true /\
create_checked create_inc gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition direct_gc {F}(o:state 64 F) ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=
forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation q s(qbb o ev rec)site f args.

Lemma gc_direct_keep {F}(s t o:state 64 F) ev rec stmt r writers:
create_checked writers stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
direct_gc o ev rec stmt s writers ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(qbb_data o x y ev rec E)).

assert(Calls:forall site f args,writes_or_reads(create_direct writers)f=true ->calls_here site f args ->preserves_lexical_invocation stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold create_direct in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply lexical_invocation_from_reached;exact(stack_inv_q stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply lexical_invocation_from_reached;exact(charge_inv_q stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;apply lexical_invocation_from_reached;exact(credit_inv_light stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }

refine(lexical_phrase_check stmt s Q (fun x y=>qbb_data o x y ev rec) (fun p=>gc_store p || arithmetic_read_only(arithmetic_reader 5)p) _ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(qbb_data o x z ev rec(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold gc_store,cc_special in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply retclear_shape in Rc;subst q.
exact(retclear_light_r x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _;reflexivity. }
subst r0;destruct Ix as(Bx & Px).
split;[exact(light_refund_store_keep x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(buffered_refund_store x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(store_light_q x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.

(* One stage Seq(If c a Skip) b, returning. *)
Lemma direct_stage_light {F}(en u last o:state 64 F) ev rec c a b ret writers:
create_checked writers a=true ->mapped u ->frame_record ev ->w2n rec+104<=w2n ev ->
reached gc_body en(Seq(If c a panLang.Skip)b)u ->(forall s,reached gc_body en a s ->direct_gc o ev rec a s writers) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m /\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m & IfRun & Rest)|(_ & IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_direct_keep u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_direct_keep u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

Lemma direct_stage_x_light {F}(en u last o:state 64 F) ev rec c a b ex writers:
create_checked writers a=true ->mapped u ->frame_record ev ->w2n rec+104<=w2n ev ->
reached gc_body en(Seq(If c a panLang.Skip)b)u ->(forall s,reached gc_body en a s ->direct_gc o ev rec a s writers) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m /\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m & IfRun & Rest)|(_ & IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_direct_keep u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(gc_direct_keep u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

(* The writer callbacks inside generic_create, restricted to the fragments its run actually reaches. *)

Definition direct_writers {F}(o:state 64 F) ev rec(en:state 64 F):=
direct_gc o ev rec(before_mark gc_m1 gc_body)en create_get /\
(forall s,reached gc_body en gc_col s ->direct_gc o ev rec gc_col s create_inc) /\
(forall s,reached gc_body en gc_rest1 s ->direct_gc o ev rec(before_mark gc_m2 gc_rest1)s create_reads).

Lemma no_direct {F}(o:state 64 F) ev rec q s:direct_gc o ev rec q s(fun _=>false).
Proof. intros site f args H;discriminate H. Qed.

Theorem direct_return_light {F}(en t o:state 64 F) ev rec ret:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->direct_writers o ev rec en ->
qbb o ev rec en ->evaluate(gc_body,en)=(Some(panSem.Return ret),t) ->
qbb o ev rec t \/
exists u last,reached gc_body en gc_rest2 u /\qbb o ev rec u /\
evaluate(gc_rest2,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M Fe Gap(W1 & Wr & W2) Ien Run.
destruct create_segments as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1).
destruct(checked_prefix_path _ _ _ _ C1 _ _ _ _ _(reached_root gc_body en)Run)as(u & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(gc_direct_keep en pre o ev rec _ None create_get K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(qbb_data o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(direct_stage_light en u last o ev rec _ _ _ _ (fun _=>false) K2 Mu Fe Gap Site(fun s R=>no_direct _ _ _ _ _)Iu Bind)as[Il|(m & IfRun & Im & Rest)].
{ left;exact(qbb_frame o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2 & S2).
destruct(checked_prefix_path _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2 & last2 & Path2 & Site2 & _ & Bind2).
destruct(caller_path_exit_frame _ _ _ _ _ Path2 _ _ Bind2)as(z2 & Back2 & Exit2);rewrite Rest in Back2;injection Back2 as <-.
destruct(before_mark_state _ _ _ _ _ Path2)as(pre2 & Exec2 & Data2).
pose proof(gc_direct_keep m pre2 o ev rec _ None create_reads K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(qbb_data o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:state_frame t=state_frame last2)by(rewrite Exit;exact Exit2).
destruct(direct_stage_light en u2 last2 o ev rec _ _ _ _ create_inc K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2 & IfRun2 & Im2 & Rest2)].
{ left;exact(qbb_frame o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.

(* A throwing generic_create either keeps banks and buffer or throws from gc_rest2 entered with them. *)
Theorem direct_throw_light {F}(en t o:state 64 F) ev rec ex:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->direct_writers o ev rec en ->
qbb o ev rec en ->evaluate(gc_body,en)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb o ev rec t \/
exists u last,reached gc_body en gc_rest2 u /\qbb o ev rec u /\
evaluate(gc_rest2,u)=(Some(Exception(strlit "EvmErr")ex),last) /\state_frame t=state_frame last.
Proof.
intros M Fe Gap(W1 & Wr & W2) Ien Run.
destruct create_segments as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1).
destruct(throwing_prefix_path _ _ _ C1 gc_body en en t _ ex(reached_root gc_body en)Run)as[Pre|(u & last & Path & Site & Bind)].
{ left;exact(gc_direct_keep en t o ev rec _ _ create_get K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(gc_direct_keep en pre o ev rec _ None create_get K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(qbb_data o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(direct_stage_x_light en u last o ev rec _ _ _ _ (fun _=>false) K2 Mu Fe Gap Site(fun s R=>no_direct _ _ _ _ _)Iu Bind)as[Il|(m & IfRun & Im & Rest)].
{ left;exact(qbb_frame o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2 & S2).
destruct(throwing_prefix_path _ _ _ C2 gc_body en m last _ ex SiteR Rest)as[Pre2|(u2 & last2 & Path2 & Site2 & Bind2)].
{ left;exact(qbb_frame o last t ev rec Exit(gc_direct_keep m last o ev rec _ _ create_reads K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path2 _ _ Bind2)as(z2 & Back2 & Exit2);rewrite Rest in Back2;injection Back2 as <-.
destruct(before_mark_state _ _ _ _ _ Path2)as(pre2 & Exec2 & Data2).
pose proof(gc_direct_keep m pre2 o ev rec _ None create_reads K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(qbb_data o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:state_frame t=state_frame last2)by(rewrite Exit;exact Exit2).
destruct(direct_stage_x_light en u2 last2 o ev rec _ _ _ _ create_inc K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2 & IfRun2 & Im2 & Rest2)].
{ left;exact(qbb_frame o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
End Qz2e89.

Module Qz2e8a.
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
Import Qz11be Qzb Qz200 Qzfc5 Qz1e Qzfa Qz1930 Qz11ad Qz2e89 Qz1f41 Qz1ced Qz2089 Qz136 Qz13e3 Qz1418 Qz1d0 Qza0 Qza1 Qzd Qzf Qz15 Qz1f44.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.



Theorem simple_dispatch_handler {F}(s t:state 64 F) ev rec op:
List.In op simple_ops ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
(forall h,reached frame_dispatch_call s(function_body(simple_decl op))h ->
state_frame h=state_frame s ->mapped h ->qbb s ev rec h ->
forall u r,evaluate(function_body(simple_decl op),h)=(r,u) ->Qz483.finish_or_error r ->qbb s ev rec u) ->
evaluate(frame_dispatch_call,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Byte Fetch M Fe Gap Sx Bf WW Call.
pose proof(reached_dispatch_entry _ s s t(n2w op)(proj1 M)(reached_root frame_dispatch_call s) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(frame_call_split s t ev rec(n2w op)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_ & Bad & _)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached frame_dispatch_call s(function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(o,t') ->
state_frame z=state_frame t' ->Qz483.finish_or_error o ->bank_words s z ev rec /\buffered_stack z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
pose proof(qbb_frame s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(qbb_frame s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B & P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(handler_return_gen _ s (dispatch_entry s(n2w op)) z op _ _ rv(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop DL Run)
as(h & t' & value & At & En & Exec & End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(handler_exception_gen _ s (dispatch_entry s(n2w op)) z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop DL Run)
as(h & t' & At & En & Exec & End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.
End Qz2e8a.

Module Qz2e8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1db0 Qz1db2 Qzd Qz2e89 Qz13eb Qz13e3 Qz171b Qz170c Qz1716 Qz200 Qz136 Qzfc5 Qz1f45 Qzd6c Qz483 Qz1033 Qz1f41 Qz1e Qze13 Qzf2c Qzd81 Qzf Qz2e8a Qz1029 Qza01 Qz84f Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Definition transient_writers f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "set_transient_storage").
Lemma transient_checked:create_checked transient_writers(function_body guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem transient_light {F}(h t o:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
qbb o ev rec h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
qbb o ev rec t.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(gc_direct_keep h t o ev rec _ r transient_writers transient_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold transient_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At (Bank & Buf) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1 Bank))as Floor.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt rv kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(high_keys_banks o x z ev rec Fr Gap _ _ Bank Buf);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At (Bank & Buf) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1 Bank))as Floor.
refine(high_keys_banks o x z ev rec Fr Gap _ _ Bank Buf).
+ exact(transient_frame_keys x z args b ls rt rv (lreach_code _ _ _ _ (proj1 M) At) En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
intros a Addr;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt rv
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a (N.le_trans _ _ _ Floor Addr)).
Qed.

Theorem transient_dispatch {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
qbb s ev rec t.
Proof.
intros Ms Fr Gap St Buf R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
refine(simple_dispatch_handler s t ev rec 93 ltac:(cbn;tauto) Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh Live z r Body Flow.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
refine(transient_light h z s bs pl rows n bo arr tx log builder msg fence first ev rec kb r
Mh Ready (proj1(proj1(proj1(proj1 Live)))) Fr Gap _ Fit Before After _ _ _ Order Live Body Flow);
now rewrite G.
Qed.
End Qz2e8b.

Module Qz2e8c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz2e78 Qz13e3 Qz200 Qz136 Qzfc5 Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz1f41 Qz2e8b Qz1e Qz2ef Qz1d0 Qzd81 Qzf Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition transient_journal (s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).

Theorem transient_initialized input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->transient_journal s ev rec ->qbb s ev rec t.
Proof.
intros D start Site Fetch Run St Buf Fr Gap (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & Before & After & J & Cap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
exact(transient_dispatch s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
(path_mapped _ _ _ _ M Site) Fr Gap St Buf R Key ltac:(change sourceBase with 2701131776 in Lo;lia)
Space Before After J Cap Sk Order Fetch Run).
Qed.
End Qz2e8c.

Module Qz2e8d.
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
Import Qz1c04 Qz1c10 Qz12c Qz362 Qz1418 Qz1b30 Qz200 Qz96 Qzd9f Qz1bf1 Qz1414 Qz1c07 Qz1e Qz13b8 Qzfa Qzf1d Qz1928 Qz1d0 Qzf Qz15 Qz1b2b Qzf40.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.



Import Qz13e3 Qz13e0 Qz136 Qz206 Qzeb Qz6f Qz2e8 Qzee5 Qza0 Qz203 Qzeeb Qzeec Qz483.

Lemma target_slot {F}(a:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
let x:=(ev+n2w 112)%w in
kept_class ev rec x /\handler_outside ev rec x /\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Sx x.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:kept_class ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia. }
exact(conj Cls(conj Hd Cell)).
Qed.

Lemma target_checked_dispatch {F}(s t:state 64 F)ev rec op fuel:
opcode_effect_check stack_effect fuel op=true ->
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros Check Fetch M Fr Gap St Call.
destruct(target_slot s ev rec Fr Gap St)as(Cls & Hand & Live).
set(a:=(ev+n2w 112)%w)in *;unfold gas_cell;fold a.
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;unfold opcode_effect_check in Check.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(phrase_cell leaf en z ev rec fuel r a _ Check M Fr Gap Cls Live Run).
destruct r as[[| | | |rv|tag ex|evt]|];exact Good ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Lemma target_load_dispatch input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call a ->
(w2n op=53 \/exists c,w2n op=jump_byte c) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->executing_stack_state a ev rec ->evaluate(frame_dispatch_call,a)=(None,out) ->
bank_words a out ev rec /\gas_cell out ev 112=gas_cell a ev 112.
Proof.
intros D start Site Test Fetch M N Sx Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(target_slot a ev rec Fe Gap Sx)as(Cls & Hd & Cell).
set(x:=(ev+n2w 112)%w)in *.
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w).
{ intros i I Diff E;apply(f_equal w2n)in E;unfold x in E.
destruct Fe as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:scratchStart<=w2n x).
{ destruct Fe as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Low;unfold x;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
assert(Post:bank_words a out ev rec /\memory out x=memory a x).
{ destruct Test as[Data|(c & Jump)].
- rewrite Data in Fetch;destruct calldata_nullary_route as(R & Fn).
exact(conj(calldata_frame_bank input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)
(nullary_cell input ctxt s0 k a out ev rec _ _ _ x D R Fn(calldata_cell_body input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls ltac:(lia))
Site Fetch M Fe Gap Hd Cell Call)).
- rewrite Jump in Fetch.
exact(conj(jump_frame_banks c a out ev rec Fetch M Fe Gap Sx Call)
(jump_frame_cell c a out ev rec x Fetch M Fe Gap Cls (Ne 0 ltac:(lia) ltac:(lia)) Hd Cell Call)). }
exact Post.
Qed.
End Qz2e8d.

Module Qz2e8e.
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
Import Qz362 Qz13eb Qz13e3 Qz45e Qz96 Qz136 Qz11a8 Qz1c07 Qzfa Qzd81 Qzf Qz1b2b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition receipt_root {F}(s:state 64 F) msg:=
exists bs pl rows n bo arr tx log builder fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs.

Lemma receipt_root_indexes {F}(s:state 64 F)msg bs pl rows n bo arr tx log builder other fence first:
receipt_root s msg ->lookup_indexes s bs pl rows n bo arr tx log builder other fence first ->
w2n sponge_frontier<=w2n bs /\
exists p rs count b ar lg tag f j,lookup_indexes s bs p rs count b ar tx lg tag msg f j.
Proof.
intros(b0 & p & rs & count & b & ar & t0 & lg & tag & f & j & R & Low)(T & Index).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & V & _).
pose proof T as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & H & _).
rewrite G in B;injection B as <-;rewrite H in V;injection V as <-.
split;[exact Low|exists p,rs,count,b,ar,lg,tag,f,j;exact(conj R Index)].
Qed.

Lemma receipt_root_low {F}(s:state 64 F)msg:
receipt_root s msg ->w2n(msg+n2w 32)%w+8<=scratchStart.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & first &
(hp & _ & _ & _ & _ & _ & Limit & _ & _ & _ & Fit & Top & _) & _).
change(w2n hp<=scratchStart)in Limit.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma below_cell {F}(a:state 64 F)ev rec x v:
w2n x+8<=scratchStart ->executing_stack_state a ev rec ->memory a x=v ->cellP a ev rec x v.
Proof.
intros Low St Eq;split;[exact St|split;[|exact Eq]].
destruct St as((_ & _ & _ & base & sp & cap & fp & top & B & _ & _ & _ & _ & Floor & _) & _).
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;left;lia.
Qed.

Lemma below_slot {F}(a:state 64 F)ev rec x:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->w2n x+8<=scratchStart ->
kept_class ev rec x /\handler_outside ev rec x /\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Live Low.
pose proof(executing_stack_floor a ev rec Live)as Floor.
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(A:forall i,i<=232 ->x<>(ev+n2w i)%w).
{ intros i Size E;rewrite E,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Low|intros i I;apply A;cbn in I;lia]|].
split;[split;[intros i I;apply A;cbn in I;lia|]|exact(below_cell a ev rec x _ Low Live eq_refl)].
intro E;rewrite E,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2e8e.

Module Qz2e8f.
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
Import Qzd80 Qz2309 Qz12c Qzd Qzb Qz96 Qzd6c Qz1e Qz2ef Qz1d0 Qza0 Qze00 Qzdf4 Qzf12 Qz17ba Qz1707 Qzd81 Qz1188 Qzf Qz819 Qza12 Qz848 Qz1a0 Qz89e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma transaction_update_root {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros R Member Field M T Body.
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec tab R Member Field)as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab.
destruct R as(h & _ & _ & _ & H & _ & _ & _ & _ & FM & Top & Fit & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo & Size & End).
assert(Cell:contained_word fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Body as[(key & value & K & V & Run)|Run].
- exact(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End
(proj1(apart_as_segments _ _)Apart _ _ Own)Cell).
- apply(runtime_delete_writes s t row hp ret Ready(proj1 M)T Run).
intros(x & k & Seg & C);pose proof(Apart _ _ x k Own Seg);unfold contained_word,segment_apart in *;lia.
Qed.

Lemma tx_jset_root {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret value
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros Value Visit Run.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(returning_jset_writer_frame root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) J Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & Te & Ke & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:heap_ptr_at en stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first).
{ apply(runtime_tables_across_journal s en bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
assert(Slot:gas_cell en tx(record_offset spec)=Word tab).
{ rewrite <-Field;unfold gas_cell;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(gas_cell(state_frame t)msg 32=gas_cell s msg 32);rewrite End.
refine(eq_trans (transaction_update_root en last bs pl rows n bo arr tx log builder msg fence first spec tab v
In Member Slot (path_mapped _ _ _ _ Map At) Te (or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval)))))) _).
exact(proj1(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp stop
Layout In Ptr After Domain Byte Frame)).
Qed.

Lemma tx_jdel_root {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros Visit Run.
destruct(runtime_jdel_prepares_table_delete_frame root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en & last & v & Seen & Eval & End & Live & Table & Key & Old & _ & hp & top & Ptr & _ & _ & _ & _ & _ & Dom & Byte & Frame)].
- exact(f_equal(fun z=>fst z (msg+n2w 32)%w)Early).
- change(gas_cell(state_frame t)msg 32=gas_cell s msg 32);rewrite End.
exact(eq_trans (transaction_update_root en last bs pl rows n bo arr tx log builder msg fence first spec tab v
Live Member (eq_trans(Old _ (transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen) Table (or_intror Eval))
(proj1(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp top
Layout Live Ptr After Dom Byte Frame))).
Qed.
End Qz2e8f.

Module Qz2e90.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1701 Qz2e9 Qz505 Qz2c1 Qz1db1 Qz1cdb Qz1038 Qz12c Qzd Qz16f2 Qz1b8 Qz170d Qz1709 Qz170b Qz1727 Qz170c Qz96 Qz136 Qz1700 Qz169f Qzd6c Qz483 Qz1e Qze13 Qz959 Qzb0 Qz95a Qz165e Qz1257 Qz30f Qz1d0 Qz2e8f Qzd81 Qzf Qz13c1 Qz1029 Qza01 Qz84f Qz848 Qz1a0 Qzc7 Qz12ce Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qz1257.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qz1257.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qz1257.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem owner_jcall_root {F}(u t:state 64 F) g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret:
owner_jcall u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
Qz1d0.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell u msg 32.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->) Before After Hg En Run.
destruct(jrow_entry u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(Qz13c1.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(rt_same u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1709.jset_lookup)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(tx_jset_root _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value
Ms Rs Before After J Cap Row Slot T K V (reached_root _ s) Run).
- pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1709.jdel_lookup)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(tx_jdel_root _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret
Ms Rs Before After J Cap Row Slot T K (reached_root _ s) Run).
Qed.
Theorem transient_journal_root {F}(e u:state 64 F) q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(function_body guestFn_set_transient_storage)e q u ->calls_here q g args ->g=strlit "jset" \/g=strlit "jdel" ->
Qz1d0.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell u msg 32.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow.
pose proof(set_transient_jcall e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:evm_quiet_fn g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return u t g args b ls rt r (proj1(proj1 Owner)) Quiet Enter Run Flow)
as(ret & ->).
exact(owner_jcall_root u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret
Owner Before After Kind Enter Run).
Qed.
Definition journal_tail_root {F}(e:state 64 F)(msg:word 64):=
forall u t g args ret,
lreach transient_body e (panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell u msg 32.

Lemma transient_root_tail {F}(e:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->journal_tail_root e msg.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz1d0.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
exact(transient_journal_root e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z
M R Before After J Cap Sk Order So L (conj eq_refl eq_refl) Kind En Body Logic.I).
Qed.
Theorem transient_root {F}(e t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell e msg 32.
Proof.
intros M R Before After J Cap Sk Order So Run.
set(a:=(msg+n2w 32)%w).
change(memory t a=memory e a).
pose proof(transient_root_tail e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
assert(Off:w2n a=w2n msg+32)by(unfold a;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Past:w2n(block_key_address bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz169f.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
rewrite <-Same.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & _).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
pose proof(Tail _ _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl) Rest)as Keep.
unfold gas_cell in Keep;fold a in Keep;rewrite Keep.
destruct(store_eval_frame _ _ _ _ E5)as(_ & _ & _ & Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[lia|].
change(w2n h+8*4<dimword 64);rewrite limit_val in Lim;change(dimword 64)with 18446744073709551616;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_root {F}(h y t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz1d0.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell y msg 32.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(tstore_transient_entry h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(Qz13c1.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(transient_root _ t bs pl rows n bo arr tx log builder msg fence first ret
Mc (rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk) Order So Run).
Qed.
End Qz2e90.

Module Qz2e91.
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
Import Qz48f Qzeec Qz505 Qz2266 Qz1d9b Qz1f2d Qz1db0 Qz1db3 Qz1db2 Qz12c Qzd Qzb Qz2e78 Qz2e8 Qz362 Qz13eb Qz13e3 Qz171b Qz170c Qz1716 Qz200 Qz96 Qz136 Qz1ccc Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz483 Qz1c07 Qz1033 Qz2e8c Qz1e Qze13 Qz1bf6 Qzfa Qz2ef Qzeb Qz1d0 Qzf2c Qza0 Qza1 Qz2e8d Qz1248 Qz1930 Qzf Qz1ced Qz1029 Qz15 Qz6f Qz1b2b Qza01 Qz84f Qzee5 Qz9b.
Import Qz2e8e Qz2e90 Qzd81.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

(* The caller supplies the handler effect. Both dispatcher exits, including
   the EvmErr handler, then preserve the observed word. *)
Lemma routed_target_cell {F} main(start a out:state 64 F)ev rec op addr name body:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP guest_table name=Some([], (body,One)) ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
handler_outside ev rec addr ->
(forall h y r,reached main start body h ->
state_frame h=state_frame a ->evaluate(body,h)=(r,y) ->finish_or_error r ->
cellP y ev rec addr(memory a addr)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intros Route Lookup Site Fetch M Fe Gap Low Hand Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,state_frame y=state_frame x ->cellP x ev rec addr(memory a addr) ->cellP y ev rec addr(memory a addr)).
{ intros x y SF St;exact(cellP_data x y ev rec addr _ (f_equal (@memory_globals _) SF) St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(((Ez & Cz & Bz & Sz) & _) & _ & Same).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev"] eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(_ & Keep).
rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same.
Qed.

Lemma simple_target_cell {F} main(start a out:state 64 F)ev rec op addr:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
handler_outside ev rec addr ->
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
cellP y ev rec addr(memory a addr)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intro Byte;exact(routed_target_cell main start a out ev rec op addr _ _ (simple_route op Byte)(simple_fn op Byte)).
Qed.

Theorem transient_target_body {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
scratchStart<=w2n rec ->executing_stack_state h ev rec ->
evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
w2n kb+32<=w2n bs ->
kept_class ev rec addr ->cellP h ev rec addr(memory h addr) ->
(w2n rec<=w2n addr \/addr=(msg+n2w 32)%w) ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(LowWord:w2n(msg+n2w 32)%w+8<=scratchStart)by
(pose proof R as(p & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Size & End & _);change(w2n p<=scratchStart)in Lim;lia).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At Current En Body Flow.
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(high_cell_step x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
assert(Away:w2n kb+32<=w2n(msg+n2w 32)%w)by lia.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(Words (msg+n2w 32)%w (or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a (N.le_trans _ _ _ Lo Addr)). }
pose proof(executing_stack_high_keys x z ev rec Fr Gap
(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body) High (proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(high_cell_step x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(tstore_site_root h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow)(proj2(proj2 Current)))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem transient_observe input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(addr=(ev+n2w 112)%w \/addr=(msg+n2w 32)%w) ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(Cells:kept_class ev rec addr /\handler_outside ev rec addr /\cellP s ev rec addr(memory s addr)).
{ destruct Mode as[->| ->];[exact(target_slot s ev rec Fr Gap St)|].
apply below_slot;[exact Fr|exact Gap|exact St|].
change(w2n heap_limit)with scratchStart in Lim;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Cells as(Clear & Hand & Live).
refine(simple_target_cell _ start s t ev rec 93 _ ltac:(cbn;tauto) Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Hst:executing_stack_state h ev rec)by exact(executing_stack_data s h ev rec (f_equal (@memory_globals _) E) St).
rewrite <-(f_equal (@memory _ _) E:memory h=memory s).
refine(transient_target_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit) Ready (proj1(proj1 Hst)) Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia) Clear _ _);try now rewrite G.
- rewrite(f_equal (@memory _ _) E:memory h=memory s);exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _) E) Live).
- destruct Mode as[->|Same];[left|now right].
pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem transient_target input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->
frame_record ev ->w2n rec+104<=w2n ev ->transient_journal s ev rec ->gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros D start Site Fetch Run St Fr Gap (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & Before & After & J & Cap).
exact(transient_observe input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first _
D Site Fetch Run St Fr Gap R Before After J Cap (or_introl eq_refl)).
Qed.
End Qz2e91.

Module Qz2e92.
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
Import SourceSemantics.

Import Base.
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
Import SourceSemantics.

Import Base.
Import Qz505 Qz1bd7 Qze14 Qzd Qz2e89 Qz96 Qz136 Qz9d Qz9c Qz2da Qz487 Qz1974 Qz1f42 Qz1f41 Qz1f44 Qz1c2f Qz1e Qz2ef Qz30f Qza1 Qz1248 Qzf Qz1029.
Import Qz1b2b Qz2e8d Qz1cc2 Qz4a8 Qz1e2 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition store_writers f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
Definition refund96(p:prog 64):bool:=match p with panLang.Store a e=>slot_write[96]a e |_=>false end.
Lemma store_checked:checked_extra_effects refund96(create_direct store_writers)(function_body guestFn_op_sstore)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz2e8e Qz1c07.

Definition store_watch (ev addr:word 64):=addr=(ev+n2w 112)%w \/w2n addr+8<=scratchStart.

Lemma store_watch_away ev addr:
frame_record ev ->store_watch ev addr ->forall i,i<=192 ->i<>112 ->addr<>(ev+n2w i)%w.
Proof.
intros(Floor & Top & _) W i B Ne Eq;change scratchEnd with 2965299200 in Top.
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct W as[->|Low].
- apply(f_equal (@w2n 64))in Eq;rewrite !E in Eq by lia;lia.
- rewrite Eq,E in Low by lia;lia.
Qed.

Lemma refund96_keep {F}(x z o:state 64 F) ev rec a e r addr:
store_watch ev addr ->slot_write[96]a e=true ->frame_record ev ->w2n rec+104<=w2n ev ->
qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->launch_flow r ->qbb o ev rec z /\memory z addr=memory x addr.
Proof.
intros Watch Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
split.
2:{ apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
apply(store_watch_away ev addr Fe Watch);cbn in In;intuition lia. }
clear addr Watch.
apply(qbb_write x z o ev rec Fe Gap(proj2(store_keeps_bindings _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j & J & E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.

Definition store_field {F}(o:state 64 F) ev rec addr(x:state 64 F):=
qbb o ev rec x /\memory x addr=memory o addr.

Lemma store_field_keep {F}(s t o:state 64 F) ev rec stmt r writers addr:
store_watch ev addr ->checked_extra_effects refund96(create_direct writers) stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s(store_field o ev rec addr)site f args) ->
store_field o ev rec addr s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->store_field o ev rec addr t.
Proof.
intros Watch Check M Fr Gap W Qs Run Flow.
set(Q:=store_field o ev rec addr).
assert(Data:forall x y,memory_globals y=memory_globals x ->Q x ->Q y)
by(intros x y Eq (B & Ptr);split;[exact(qbb_data o x y ev rec Eq B)|rewrite(f_equal (@fst _ _) Eq:memory y=memory x);exact Ptr]).
assert(Away:forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w).
{ intros i I;apply(store_watch_away ev addr Fr Watch);cbn in I;intuition lia. }
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(Data x y E)).

assert(Calls:forall site f args,writes_or_reads(create_direct writers)f=true ->calls_here site f args ->preserves_lexical_invocation stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold create_direct in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
split;[exact(stack_inv_q stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
assert(Keep:kept_class ev rec addr /\cellP x ev rec addr(memory x addr)).
{ destruct Watch as[->|Low].
- destruct(target_slot x ev rec Fr Gap (proj1(proj1 Ix)))as(A & _ & Bx);exact(conj A Bx).
- destruct(below_slot x ev rec addr Fr Gap (proj1(proj1 Ix)) Low)as(A & _ & Bx);exact(conj A Bx). }
destruct Keep as(Clear & Sx).
exact(eq_trans(proj2(proj2(packet_stack_writer _ s ev rec _ _ M Fr Gap Clear site f args Se Here x b ls rt r0 z At Sx En Body Fl)))Ptr).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
split;[exact(charge_inv_q stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1cc2.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite <-Ptr;exact(slot3_body_keep(set_locals ls(dec_clock x))z ev _ state_charge_leaves r0(proj1 Mx)Ev
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply lexical_invocation_from_reached;intros x b ls rt r0 z At (Ix & Ptr) En Body Fl.
split;[exact(credit_inv_light stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1cc2.credit_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite <-Ptr;exact(slot3_body_keep(set_locals ls(dec_clock x))z ev _ [strlit "min"] r0(proj1 Mx)Ev
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }

refine(lexical_phrase_check stmt s Q Data (fun p=>refund96 p || arithmetic_read_only(arithmetic_reader 5)p) _ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
destruct(refund96_keep x z o ev rec _ _ r0 addr Watch Sp Fr Gap (proj1 Ix) Body Fl)as(Qz & Ptr).
exact(conj Qz(eq_trans Ptr(proj2 Ix))).
Qed.

Definition store_observation {F}(o:state 64 F) ev rec(x:state 64 F):=
qbb o ev rec x /\gas_cell x ev 112=gas_cell o ev 112.
End Qz2e92.

Module Qz2e93.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1db4 Qz1daf Qz1da1 Qz1cdc Qz1da2 Qz1cdd Qz1db0 Qzd Qz258 Qz2e89 Qz13eb Qz170d Qz1727 Qz136 Qz1ccc Qz1f45 Qz169f Qz483 Qz1033 Qz1f41 Qzf33 Qz1e Qze13 Qz959 Qz3bb Qz95a Qz1d0 Qzf Qz1029 Qza01 Qz84f Qz9b.
Import Qz2ef Qz1f44 Qz96 Qz12c Qz505 Qzeec Qz1f2d Qz785 Qz1248 Qz2266 Qz1b2b Qz2e8d Qza1 Qzfc5 Qz487 Qza0 Qz30f Qz489.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Definition load_writers f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").



Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Definition load_allowed f:=stack_effect f || arithmetic_reader 5 f || load_writers f.
Lemma load_allowed_ok:invariant_check neutral_statement load_allowed(function_body guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma high_target_banks {F}(origin s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
qbb origin ev rec s ->gas_cell s ev 112=gas_cell origin ev 112 ->
qbb origin ev rec t /\gas_cell t ev 112=gas_cell origin ev 112.
Proof.
intros Fr Gap G W Q Ptr;split;[exact(high_keys_banks origin s t ev rec Fr Gap G W (proj1 Q)(proj2 Q))|].
rewrite <-Ptr;unfold gas_cell;apply W.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition load_writer_run {F}(h x z:state 64 F):=
exists site f args body ls rt r,
load_writers f=true /\lreach(function_body guestFn_op_sload)h site x /\calls_here site f args /\
Qz1d0.entry_call x f args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(r,z) /\finish_or_error r.

Theorem sload_observe {F}(I:state 64 F->Prop)(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->I x ->I y) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation (function_body guestFn_op_sload) h (fun x=>qbb h ev rec x /\I x) site f args) ->
(forall x z,load_writer_run h x z ->qbb h ev rec x ->I x ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->
I h ->qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
set(Q:=fun y:state 64 F=>qbb h ev rec y /\I y).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y _ Eq D By (B & Ptr);split;[exact(qbb_data h x y ev rec Eq B)|exact(Keep x y Eq D By Ptr)]).
assert(Lift:forall x z,load_writer_run h x z ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->
qbb h ev rec x ->I x ->Q z).
{ intros x z Call G H B W;exact(conj(high_keys_banks h x z ev rec Fr Gap G H (proj1 B)(proj2 B))(High x z Call B W G H)). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move load_allowed _ M load_allowed_ok r t (conj Live Init) Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold load_allowed in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply lexical_invocation_from_reached;exact(StackStep site f args Stack Here).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W). }
pose proof Ch as Writer.
unfold load_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (W & Saved) En Body Flow.
assert(Call:load_writer_run h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(Lift x z Call _ _ W Saved);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At (W & Saved) En Body Flow.
assert(Call:load_writer_run h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
refine(Lift x z Call _ _ W Saved);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ Floor A)))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
refine(Lift x z Call _ _ W Saved).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- intros addr A;exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body addr (N.le_trans _ _ _ Floor A)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
refine(Lift x z Call _ _ W Saved).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W)))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W))) H) Body).
Qed.

Theorem sload_frame {F}(I:state 64 F->Prop)(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x y,memory_globals y=memory_globals x ->I x ->I y) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation (function_body guestFn_op_sload) h (fun x=>qbb h ev rec x /\I x) site f args) ->
(forall x z,qbb h ev rec x ->I x ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->
I h ->qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
exact(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames (fun x y Eq _ _=>Keep x y Eq) StackStep
(fun x z _=>High x z) Init Live Run Good).
Qed.

Theorem sload_light {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\gas_cell t ev 112=gas_cell h ev 112.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
refine(sload_frame (fun x=>gas_cell x ev 112=gas_cell h ev 112) h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ eq_refl Live Run Good).
- intros x y Eq Ptr;unfold gas_cell;rewrite(f_equal (@fst _ _) Eq:memory y=memory x);exact Ptr.
- intros site f args Stack Here x b ls rt o z At (W & Ptr) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(target_slot x ev rec Fr Gap (proj1(proj1 W)))as(Clear & _ & Sx).
exact(eq_trans(proj2(proj2(packet_stack_writer _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x z W Ptr G H;exact(proj2(high_target_banks h x z ev rec Fr Gap G H W Ptr)).
Qed.
End Qz2e93.

Module Qz2e94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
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
Import Qz48f Qz2185 Qz1db0 Qz10bb Qz11be Qzd Qzb Qz2089 Qz1418 Qz13eb Qz13e3 Qz1727 Qz200 Qz136 Qz1ccc Qzfc5 Qz1f45 Qz169f Qz483 Qz1033 Qz1f41 Qz1f44 Qz1e Qz95b Qz959 Qzfa Qz95a Qz30f Qz1d0 Qza0 Qz1930 Qzf Qz1ced Qz1029 Qza01 Qz84f Qz2e92.
Import Qz2e93.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma sstore_route:exists n,dispatch_route(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Lemma sstore_fn:FLOOKUP guest_table(strlit "op_sstore")=Some([], (function_body guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem store_dispatch_handler {F}(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
(forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->mapped h ->qbb s ev rec h ->
forall u r,evaluate(function_body guestFn_op_sstore,h)=(r,u) ->Qz483.finish_or_error r ->qbb s ev rec u) ->
evaluate(frame_dispatch_call,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Fetch M Fe Gap Sx Bf WW Call.
pose proof(reached_dispatch_entry _ s s t(n2w 85)(proj1 M)(reached_root frame_dispatch_call s) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w 85))(strlit "op")(n2w 85)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(frame_call_split s t ev rec(n2w 85)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_ & Bad & _)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(o,t') ->
state_frame z=state_frame t' ->Qz483.finish_or_error o ->bank_words s z ev rec /\buffered_stack z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
pose proof(qbb_frame s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(qbb_frame s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B & P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(handler_return_gen _ s (dispatch_entry s(n2w 85)) z 85 _ _ rv sstore_route sstore_fn(proj1 M)Hop DL Run)
as(h & t' & value & At & En & Exec & End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(handler_exception_gen _ s (dispatch_entry s(n2w 85)) z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop DL Run)
as(h & t' & At & En & Exec & End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.

Definition table_store_frames {F}(s h:state 64 F) ev rec lower:=
forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->qbb s ev rec x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(forall k,List.In k Qz1ccc.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).


Import Qz96.
Definition store_table_word {F}(s h:state 64 F) ev rec lower (watch:word 64):=
forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->qbb s ev rec x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
memory z watch=memory x watch.

Theorem store_light_word {F}(s h t:state 64 F) ev rec kb bs lower r watch:
store_watch ev watch ->w2n kb+32<=w2n watch ->w2n(block_key_address bs)+52<=w2n watch ->
store_table_word s h ev rec lower watch ->
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
table_store_frames s h ev rec lower ->
store_field s ev rec watch h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->store_field s ev rec watch t.
Proof.
intros Watch KLow SLow Extra M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(store_field_keep h t s ev rec _ r store_writers watch Watch store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold store_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (W & Ptr) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
destruct(storage_key_around guestFn_op_sstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
split;[|exact(eq_trans(Words watch(or_intror KLow))Ptr)].
refine(high_keys_banks s x z ev rec Fr Gap _ _ (proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At (W & Ptr) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
split;[|exact(eq_trans(Words watch(or_intror SLow))Ptr)].
refine(high_keys_banks s x z ev rec Fr Gap _ _ (proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ Floor A)))).
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f storage_table_writers)by(unfold storage_table_writers;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G & Words).
split;[exact(high_keys_banks s x z ev rec Fr Gap G Words (proj1 W)(proj2 W))|].
exact(eq_trans(Extra site f args x b ls rt v z In At Here W En Body ltac:(lia))Ptr).
Qed.

Theorem store_light {F}(s h t:state 64 F) ev rec kb bs lower r:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
table_store_frames s h ev rec lower ->
store_observation s ev rec h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->store_observation s ev rec t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
pose proof(executing_stack_floor h ev rec(proj1(proj1(proj1 Live))))as Floor.
assert(High:w2n rec<=w2n(ev+n2w 112)%w).
{ pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(store_light_word s h t ev rec kb bs lower r (ev+n2w 112)%w (or_introl eq_refl)
ltac:(lia) ltac:(lia) _ M Fr Gap Kb Fit Fits All Frames Live Run Good Time).
intros site f args x body ls rt v z In At Here Q En Body Bound.
exact(proj2(Frames site f args x body ls rt v z In At Here Q En Body Bound) _ High).
Qed.
End Qz2e94.

Module Qz2e95.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d.
Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c.
Import Qz847 Qz1bd.
Import Qz848.
Import Qz2c1 Qz849 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820 Qz12c.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311 Qz428 Qzaf Qzed.
Import Qz9e2 Qz9fa Qz9e1 Qz45e Qz2ef.
Import Qz9fb Qzc2c Qz7a5.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz45e Qz9fa.
Import Qza02 Qzcbc Qz7a6 Qz7a5 Qz9fb Qz9b0 Qz342 Qz9f7 Qz34e Qz2c1.
Import alignment.
Import Qz1718 Qz1623 Qz1624 Qz1622 Qz1719 Qz200 Qzcbc Qzcbd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz1bc1 Qz1bc2 Qzd02 Qzd6c Qzd6e Qza01 Qz1518 Qze13.
Import Qz1a0 Qz222d Qz2e78.
Theorem dispatch_key_limits input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
exists bs kb,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) /\
w2n kb+32<=w2n heap_limit /\w2n(block_key_address bs)+52<=w2n heap_limit.
Proof.
intros D start Site.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(bs & kb & Lo & Al & Bs & Wk & Space).
exists bs,kb;split;[exact Bs|];split;[exact Wk|].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz26.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block & B & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From))in Bs;rewrite B in Bs;injection Bs as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D) Visit)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
destruct(initialized_tail_state_record input ctxt s0 k st D Visit)as(bs2 & top & BB & Hp & High).
rewrite B in BB;injection BB as <-.
unfold heap_ptr_at in Hp;rewrite Pt in Hp;injection Hp as <-.
lia.
Qed.
End Qz2e95.

Module Qz2e96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz2e78 Qz13e3 Qz200 Qz136 Qzfc5 Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz1f41 Qz2e8b Qz1e Qz2ef Qz1d0 Qzd81 Qzf Qz15.
Import Qz1f44 Qz2e91 Qz2e8d Qz13eb Qz12c Qz483 Qz2e92.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzd Qz2e94 Qz2e95 Qz2e79 Qz95b Qza01 Qz1e3 Qza0.

Definition store_sites lower (s:S)(ev rec:word 64):=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->table_store_frames s h ev rec lower.

Theorem store_initialized_target input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->store_observation s ev rec t.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(dispatch_key_limits input ctxt s0 k s D Site)as(bs & kb & Bs & Key & Fit & Fits).
assert(Handler:forall h z r,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,z) ->finish_or_error r ->
store_observation s ev rec z).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:store_observation s ev rec h).
{ split;[exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
unfold gas_cell;rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(store_light s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _ (Frames h At E) Live Body Flow ltac:(lia)).
- rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Key.
- intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & B & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in B;injection B as <-;exact Sk.
}
split.
- refine(store_dispatch_handler s t ev rec Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(target_slot s ev rec Fr Gap St)as(_ & Hand & _).
refine(routed_target_cell frame_dispatch_call s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack & Obs) & Bz) & Slot).
destruct(target_slot z ev rec Fr Gap Stack)as(_ & _ & Cells).
unfold gas_cell in Slot;now rewrite <-Slot.
Qed.
End Qz2e96.

Module Qz2e97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2165 Qz22d0 Qz2185 Qz257 Qz1aab Qz1ab4 Qz1ccc Qz1f41 Qz1e Qz1d0 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Definition store_allow f:=gs_allow f ||gallow["get_account_optional";"get_pre_state_account_optional";"get_storage_original";"htab_has";"htab_new";"jset";"set_storage";"warm_storage_key"]f.
Lemma store_allow_checked:List.forallb store_allow storage_table_writers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma store_keys_checked:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
List.forallb(Qz257.entry_ok k store_allow)(functions guestAst))Qz1ccc.frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem table_write_keys {F}(s x z:state 64 F) ev rec f args body ls rt v:
mapped x ->List.In f storage_table_writers ->qbb s ev rec x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall k,List.In k Qz1ccc.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M In Live En Run k K.
pose proof(proj1(List.forallb_forall _ _)store_keys_checked k K)as Check.
apply orb_true_iff in Check as[E|Chk].
- apply bool_decide_spec in E;subst k.
destruct(proj1(proj2(proj1(proj1 Live))))as(base & cap & top & _ & _ & Ptr & _).
assert(W:List.In f sstore_writers)by(exact(or_intror(or_intror In))).
rewrite Ptr;exact(write_scratch x z top f args body ls rt v M W Ptr En Run).
- pose proof(proj1(List.forallb_forall _ _)store_allow_checked f In)as A.
exact(Qz257.run_keeps_key k store_allow Chk(body,set_locals ls(dec_clock x))(proj1 M)
(Qz257.allowed_callee k store_allow Chk x f args body ls rt (proj1 M) En A)_ _ Run).
Qed.
End Qz2e97.

Module Qz2e98.
Import Qz1a70 Qz24a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1dae Qz214d Qz2150 Qz2151 Qzd Qz170c Qz136 Qz12f2 Qzf33 Qz1e Qze13 Qz30f Qza0 Qza1 Qz116a Qzf Qz1029 Qza01 Qz84f Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem store_warm_reserved {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b site args:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
preserves_reservations h x bs tx msg fence first /\
exists c d,linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev c d.
Proof.
intros M Links Ev Fr Kb Lo Hi Order All At Here.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
set(Q:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
preserves_reservations h u bs tx msg fence first /\
exists c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(Move:forall u z,state_frame z=state_frame u ->Q u ->Q z).
{ intros u z Eq (E & Pass & c & d & L).
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[intros X R;exact(preserve_reservations_frame u z _ _ _ _ _ Eq X (Pass X R))|exists c,d].
exact(linked_driver_same_data u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal (@memory_globals _) Eq)(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq)L). }
assert(Initial:Q h)by(split;[exact Ev|split;[exact(fun _ R=>R)|now exists a,b]]).
assert(Calls:lexical_frame_calls opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(E & Pass & c & d & Lu).
destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run E (All q u Visit))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(Move z (state_frame z) eq_refl);split;[rewrite Gl;exact E|].
split.
{ intros X R.
refine(buffer_reservations u z kb bs pl rows n bo arr tx log builder msg fence first
(proj1 Lu) Lo Hi Order Gl D B _ X (Pass X R)).
intros addr Low Clear KeyClear.
destruct Eff as[Stack|[Key|Sk]].
- apply Stack;intro Bad;pose proof(stack_cells_high ev addr Fr Bad).
change scratchStart with (w2n heap_limit)in Low;lia.
- exact(Key addr Clear).
- exact(Sk addr KeyClear). }
refine(sstore_links_step u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr Lo Hi Order Lu _ D B Eff).
pose proof(Qz1dae.rfq_of bs pl rows n bo arr tx log builder msg fence first ev kb Lo Hi u (proj1 Lu))as R.
destruct Eff as[Stack|[Key|Sk]].
- refine(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B _)).
intros addr (Low & _);apply Stack;intro Bad;pose proof(stack_cells_high ev addr Fr Bad);change scratchStart with (w2n heap_limit)in Low;lia.
- exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B(fun addr H=>Key addr(proj2 H)))).
- exact(runtime_storage_key_frame u z bs pl rows n bo arr tx log builder msg fence first
(proj1 Lu)(proj1 Order)(proj2 Order)Gl D B Sk). }
exact(proj2(Move (state_frame x) x eq_refl(sstore_before_warm h x Q site args(proj1 M)
(Move h (state_frame h)eq_refl Initial)Calls At Here))).
Qed.
End Qz2e98.

Module Qz2e99.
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
Import Qzd80 Qze0e Qz24a0 Qz29c2 Qz1a70 Qz1f32 Qz1724 Qzf11 Qzf1f Qz12c Qzd Qz170a Qzf2b Qz1b8 Qz170d Qz1727 Qz170f Qz136 Qzf32 Qz1e Qze13 Qze02 Qzb0 Qz17dd Qz8a Qza0 Qz769 Qz18d2 Qzd81 Qzf Qza12 Qza01 Qz84f Qz1726 Qz848 Qzc7.
Import Qz1701.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* The storage key already belongs to the message layout.  Use that
   separation to admit a resident query without ordering the warm tables. *)
Lemma packet_warm_storage {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
216<=w2n bs ->mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
packet_reservations c t bs tx msg fence first (fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:table_address b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold gas_cell in Slot;rewrite Slot;reflexivity).
assert(Field:gas_cell e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(table_address b)).
{ unfold gas_cell in *;cbn[owner_record record_offset];rewrite Tb;exact(theword_cell x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(rollback_warm_members e hp fl ev msg old fresh warm a b _ Wm Gr(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(gas_cell e msg 160=Word(table_address b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
assert(Q:warm_query b hp(block_key_address bs)).
{ right;refine(allocated_region_supplies_resident_query hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size (-> & ->) Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_ & _ & _ & _ & TF & FM & _).
pose proof(proj2 Order)as BT.
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
assert(Pre:preserves_reservations c e bs tx msg fence first).
{ refine(buffer_reservations c e (n2w 88) bs pl rows n bo arr tx log builder msg fence first Rx
(N.le_refl 88) _ Order G1 D1 B1 (fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(packet_reservations_trans c e _ bs tx msg fence first (fun _ _=>True) (packet_reservations_low c e _ _ _ _ _ _ Pre _) _).
{ intros ptr LoP _;apply U1;right;lia. }
refine(packet_reservations_trans e u2 _ bs tx msg fence first (fun _ _=>True) _ (packet_reservations_frame u2 _ bs tx msg fence first (fun _ _=>True) Final)).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations e bs tx msg fence first base X Re RX)as Tables.

assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(warm_query_owned e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables
(or_intror Field) Tb2 Hp Q T K V Run2)as(Post & Keep & _).
split;[exact(runtime_table_restriction u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc (or_intror Hit) Cell).
Qed.
End Qz2e99.

Module Qz2e9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz2185 Qz1cdc Qzd Qz2e78 Qz2e79 Qz13eb Qz13e3 Qz170d Qz1727 Qz200 Qz136 Qz26 Qz1bc3 Qz1bc4 Qz169f Qz1f41 Qz2e96 Qzf33 Qz1e Qz2ef Qz30f Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz1029 Qz15 Qza01 Qz84f Qz2e97 Qz2e98.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import asm.
Import alignment.
Import Qz1a70 Qz29c2 Qz2e99.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition store_memory lower(s:S)(ev rec:word 64):=
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site f args x body ls rt v z,List.In f (List.tl storage_table_writers) ->
lreach opcode h site x ->calls_here site f args ->qbb s ev rec x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.

Import Qz2e94 Qz2e7a Qz12c.

Lemma warm_store_words input ctxt s0 k (s:S) ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
executing_stack_state s ev rec ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site args x body ls rt v z,
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->qbb s ev rec x ->
Qz1d0.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
(preserves_reservations s x bs tx msg fence first /\
packet_reservations x z bs tx msg fence first (fun _ _=>True)) /\
gas_cell z msg 32=gas_cell x msg 32 /\(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).
Proof.
intros D start Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Vis))as Mx.
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u H;pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ H))as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site Path)as(bl & Bh & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in Bh;injection Bh as <-;exact Sk. }
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
destruct(store_warm_reserved h x bs pl rows n bo arr tx log builder msg fence first ev kb a b site args
Mh Rh ltac:(rewrite G;exact(proj1(proj1 Ex))) Fr ltac:(rewrite G;exact Key)
ltac:(change sourceBase with 2701131776 in Lo;lia) Space Order All Vis Here)as(Pass & c & d & R & Car & Links).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
split.
{ split.
- intros X R0;exact(Pass X (preserve_reservations_frame s h _ _ _ _ _ E X R0)).
- assert(Base:216<=w2n bs)by(change sourceBase with 2701131776 in Lo;lia).
destruct(linked_driver_same_data x (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first ev c d
eq_refl eq_refl eq_refl (conj R(conj Car Links)))as(_ & (fl & Rows) & _).
pose proof(packet_warm_storage (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first
ev fl c d v Base Mx Fr (proj1(proj1(proj1(proj1 Q)))) (All site x Vis) Rows Links Order R' Run)as Keep.
intros X R0;exact(Keep X (preserve_reservations_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ eq_refl X R0)). }
split.
- exact(storage_warm_root (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first ev v
Mx Fr (proj1(proj1(proj1(proj1 Q)))) (All site x Vis) Links Order R' Run).
- intros addr Low.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' (proj1(proj1(proj1(proj1 Q)))) Fr Links (All site x Vis) Order Run addr
(N.le_trans _ _ _(executing_stack_floor x ev rec(proj1(proj1 Q))) Low)).
Qed.

Theorem store_sites_warm input ctxt s0 k (s:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
executing_stack_state s ev rec ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
store_memory lower s ev rec ->store_sites lower s ev rec.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Vis))as Mx.
split;[exact(table_write_keys s x z ev rec f args body ls rt v Mx In Q En Run)|].
destruct In as[<-|Other].
2:{ exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time). }
exact(proj2(proj2(warm_store_words input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
Qed.

Definition store_packet_calls {F} lower(s:state 64 F)(ev rec watch:word 64):=
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site f args x body ls rt v z,List.In f (List.tl storage_table_writers) ->
lreach opcode h site x ->calls_here site f args ->qbb s ev rec x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
memory z watch=memory x watch.

Definition store_recipient_calls {F} lower(s:state 64 F)(ev rec msg:word 64):=
store_packet_calls lower s ev rec (msg+n2w 32)%w.

Theorem store_recipient_frames input ctxt s0 k (s:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
executing_stack_state s ev rec ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
store_recipient_calls lower s ev rec msg ->
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
store_table_word s h ev rec lower (msg+n2w 32)%w.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- exact(proj1(proj2(warm_store_words input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
Qed.

Import Qz2e80.
Theorem store_packet_frames input ctxt s0 k (s:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
executing_stack_state s ev rec ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
packet_word s bs tx msg fence first watch ->store_packet_calls lower s ev rec watch ->
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
store_table_word s h ev rec lower watch.
Proof.
intros D start Site Ex Fr L WordAt Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- destruct(proj1(warm_store_words input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))as(Pass & Keep).
destruct WordAt as(X & base & len & RT & Own & High & Cell).
exact(proj2(Keep X (Pass X RT)) base len watch Own I High Cell).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
Qed.
End Qz2e9a.

Module Qz2e9b.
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
Import Qz9cc Qz2248 Qz22cc Qz1a70 Qz234e Qz2355 Qz1170 Qz848 Qz89e Qz2249 Qz21ff Qz1d89 Qz212b Qz12c Qzd Qzb Qz170d Qz45e Qz1a9c Qz26 Qzd6c Qz1886 Qz1e Qz95b Qz1abf Qz1abb Qz1ac1 Qz2ef Qz7ca Qz1d0 Qza0 Qz2e7d Qz1e3 Qzd81 Qz1199 Qzf Qz15 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation body:=(function_body guestFn_set_storage).
Definition receipt_write_layout {F}(s:state 64 F)msg:=
exists bs pl rows n bo arr tx log builder fence first target kb,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
has_word s(strlit "addr")target /\has_word s(strlit "key")kb /\
((created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))) /\
forall account after v,reached body s(function_body guestFn_get_account_optional)account ->
state_frame account=state_frame s ->has_word account(strlit "addr")target ->
evaluate(function_body guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->
exists prior address lo items,
floored_rows after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Theorem set_storage_recipient input ctxt s0 k lower s t msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
receipt_write_layout s msg ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start Visit U P (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & target & kb &
Tables & Sponge & B & L & Addr & Key & Route & Post) Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
destruct(Post account after v At Entry Arg Read)as(prior & address & lo & items & Ra).
pose proof(rt_same s account _ _ _ _ _ _ _ _ _ _ _ _ Tables (f_equal (@memory 64 _) Entry)
(f_equal (@globals 64 _) Entry)(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry))as Ta.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Witness:forall x y rv,reached body s after_block_read x ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->
records_effect bs pl rows n bo arr tx log builder msg fence first x y).
{
intros x y rv AtW Rm Wit.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' & nib & Found & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in Found;injection Found as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Wit)as Tl.
destruct(returning_witness_block_heap_effect input ctxt s0 k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) ltac:(lia) Nib Before Wit)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(records_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt s0 k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm ltac:(lia) Nib Before Wit) H Dom Be Keep). }
assert(Both:call_records account after tx msg /\
(created_key en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca
(read_indexes_state_frame s account bs tx Entry Ix))as(Kp & Kb).
split.
+ refine(proj2(resident_optional bs pl rows n bo arr tx log builder msg fence first body s M
(fun z=>call_records account z tx msg) _ _ _ _ account after target v At Ta Kp Kb Arg Read
(call_records_frame account account tx msg eq_refl))).
* intros x y _ E I;exact(call_records_trans account x y tx msg I(call_records_frame x y tx msg E)).
* intros x y addr R T Mx _ A Mark I.
exact(call_records_trans account x y tx msg I(call_records_read x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr R T (or_introl eq_refl)(or_introl eq_refl) Mx A Mark)).
* intros x y addr rv R T Mx _ _ Mark I.
exact(call_records_trans account x y tx msg I(call_records_block x y bs pl rows n bo arr tx log builder msg fence first rv R T Mx Mark)).
* intros x y rv Reach R Body I;destruct(Witness x y rv Reach R Body)as(T & Pass).
exact(conj T(call_records_trans account x y tx msg I Pass)).
+ left;refine(created_key_keep after en bs tx msg fence first target
(preserve_reservations_frame after en bs tx msg fence first Frame) _).
refine(created_key_keep account after bs tx msg fence first target _ Ca).
exact(resident_reservations input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1e3.reached_trans _ _ _ _ _ _ Visit At) U P Read ltac:(lia) Sponge target Kp Kb Arg Ta).
- split;[|right;exact Pos].
exact(proj2(records_optional bs pl rows n bo arr tx log builder msg fence first body s M Witness
account after target v At Ta
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read)). }
destruct Both as(Pass & Pos).
pose proof(call_records_trans s account after tx msg (call_records_frame s account tx msg Entry) Pass)as Save.
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(rows_frame_step after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
assert(Low:88<=w2n log)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
pose proof(receipt_storage_update en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
Me Re B Low L Ad K Ox Pos Tail)as Keep.
destruct Save as(Saved & _);unfold gas_cell in *.
rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Frame:memory en=memory after);exact Saved.
Qed.
End Qz2e9b.

Module Qz2e9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1cdf Qz2185 Qz1cdd Qz10bb Qz12c Qzd Qzb Qz200 Qz1bc4 Qz169f Qz1f41 Qze13 Qz1abf Qz7ca Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qz2e87 Qz2e88 Qz2e86 Qz1e3 Qzf Qza12 Qz1029 Qz15 Qz2e9a.
Import Qz24aa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import list.
Import ListNotations.
Import Qz2e9b.

Definition store_read_layout {F}(start c:state 64 F)msg (original:bool):=
exists ws item kb bs pl rows n bo arr tx log builder fence first,
witness_cache_after_workspaces start ws /\w2n ws<=w2n msg /\apart_from(recipient_region msg)item /\
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first /\
if original then exists addr,readable_block c bs addr /\has_word c(strlit "addr")addr
else storage_key_order bs tx.

Definition store_table_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec msg:=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
forall site f args x body ls rt v z,List.In f (List.tl storage_table_writers) ->
lreach (function_body guestFn_op_sstore)h site x ->calls_here site f args ->qbb s ev rec x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" ->store_read_layout start(set_locals ls(dec_clock x))msg true) /\
(f=strlit "get_storage" ->store_read_layout start(set_locals ls(dec_clock x))msg false) /\
(f=strlit "set_storage" ->receipt_write_layout(set_locals ls(dec_clock x))msg).

Theorem store_calls_from_layout input ctxt s0 k lower (s:S) ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
store_table_duties start lower s ev rec msg ->store_recipient_calls lower s ev rec msg.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old & Current & Write).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Enter.
pose proof(reached_trans _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=guest_table)by exact(path_code Qz15.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Site).
pose proof(lreach_code _ _ _ _ (path_code _ _ Cs _ _ At) Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP guest_table(strlit "get_storage_original")=Some
([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Work & Low & Sep & Cache & addr & Key & Addr).
exact(original_recipient input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb
D Site Visit U P Cut Work Low Sep Cache Key Addr Run).
- assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Work & Low & Sep & Cache & Order).
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site Visit)as(b & Hb & Sk).
pose proof Cache as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
rewrite Bs in Hb;injection Hb as <-.
exact(current_recipient input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb
D Site Visit U P Cut Work Low Sep Cache Sk Order Run).
- assert(Fn:FLOOKUP guest_table(strlit "set_storage")=Some
([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(function_body guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(set_storage_recipient input ctxt s0 k lower _ z msg v D
(reached_trans _ _ _ _ _ _ Site Visit) U P (Write eq_refl) Run Time).
Qed.
End Qz2e9c.

Module Qz2e9d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1cdf Qz2185 Qz1cdd Qz10bb Qz12c Qzd Qzb Qz200 Qz1bc4 Qz169f Qz1f41 Qze13 Qz1abf Qz7ca Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qz2e87 Qz2e88 Qz2e86 Qz1e3 Qzf Qza12 Qz1029 Qz15 Qz2e9a.
Import Qz24aa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import list.
Import ListNotations.
Import Qz2e7f Qzf20 Qz819.

Definition packet_read_layout {F}(start c:state 64 F)msg watch (original:bool):=
exists ws item kb bs pl rows n bo arr tx log builder fence first X base len,
runtime_tables_owning c bs tx msg fence first X /\X base len /\contained_word base len watch /\
w2n msg+176<=w2n base /\216<=w2n bs /\
witness_cache_after_workspaces start ws /\w2n ws<=w2n base /\apart_from(watched_region base len)item /\
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first /\
if original then exists addr,readable_block c bs addr /\has_word c(strlit "addr")addr
else storage_key_order bs tx.

Definition packet_table_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec msg watch:=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
forall site f args x body ls rt v z,List.In f (List.tl storage_table_writers) ->
lreach (function_body guestFn_op_sstore)h site x ->calls_here site f args ->qbb s ev rec x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch true) /\
(f=strlit "get_storage" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch false) /\
(f=strlit "set_storage" ->receipt_write_packet_layout(set_locals ls(dec_clock x))msg watch).

Theorem packet_calls_from_layout input ctxt s0 k lower (s:S) ev rec msg watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
packet_table_duties start lower s ev rec msg watch ->store_packet_calls lower s ev rec watch.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old & Current & Write).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Enter.
pose proof(reached_trans _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=guest_table)by exact(path_code Qz15.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Site).
pose proof(lreach_code _ _ _ _ (path_code _ _ Cs _ _ At) Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP guest_table(strlit "get_storage_original")=Some
([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & X & base & len & RT & Own & Cell & High & Floor & Work & Low & Sep & Cache & addr & Key & Addr).
exact(original_packet_word input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb X base len watch
D Site Visit U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & X & base & len & RT & Own & Cell & High & Floor & Work & Low & Sep & Cache & Order).
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site Visit)as(b & Hb & Sk).
pose proof Cache as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
rewrite Bs in Hb;injection Hb as <-.
exact(current_packet_word input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch
D Site Visit U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run).
- assert(Fn:FLOOKUP guest_table(strlit "set_storage")=Some
([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(function_body guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(set_storage_packet input ctxt s0 k lower _ z msg watch v D
(reached_trans _ _ _ _ _ _ Site Visit) U P (Write eq_refl) Run Time).
Qed.
End Qz2e9d.

Module Qz2e9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz2185 Qzd Qz200 Qz1f41 Qz30f Qz1d0 Qza0 Qz2e7f Qz2e9c Qz2e9d Qz2e86 Qzf20 Qzf Qz819 Qza12 Qz1029 Qz1a0 Qzc46.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import list.
Import ListNotations.
Definition cache_packet_word {F}(c:state 64 F)msg watch:=
exists bs tx fence first X base len,
216<=w2n bs /\runtime_tables_owning c bs tx msg fence first X /\
X base len /\w2n msg+176<=w2n base /\contained_word base len watch /\
forall hp ws item,witness_storage_cache c hp ws item ->apart_from(watched_region base len)item.

(* The frame boundaries are existential in store_read_layout. Only the
   block and transaction handles must agree, via the two globals. *)
Lemma packet_read_owned {F}(start c:state 64 F)msg original watch:
store_read_layout start c msg original ->cache_packet_word c msg watch ->
packet_read_layout start c msg watch original.
Proof.
intros (ws & item & kb & bs' & pl & rows & n & bo & arr & tx' & log & builder & f & i &
Work & Low & _ & Cache & Read)
(bs & tx & fence & first & X & base & len & Floor & RT & Own & High & Cell & Gap).
pose proof Cache as((hp & _ & _ & _ & _ & Ready) & _ & _ & top & _ & _ & _ &
(P & _ & _ & _ & TF & FM & MF & FH & B & T & _) & _).
pose proof RT as(h & os & fs & ws0 & H & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Rest).
rewrite Bs in B;injection B as <-.
rewrite Ts in T;injection T as <-.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(R:runtime_tables_owning c bs tx msg f i X).
{ exists h,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,f,i,X,base,len.
assert(Lo:w2n ws<=w2n base)by lia.
exact(conj R(conj Own(conj Cell(conj High(conj Floor(conj Work(conj Lo
(conj (Gap hp ws item Ready)(conj Cache Read))))))))).
Qed.

Definition packet_store_sites {F}(s:state 64 F) lower ev rec msg watch:=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
forall site f args x body ls rt v z,List.In f (List.tl storage_table_writers) ->
lreach (function_body guestFn_op_sstore)h site x ->calls_here site f args ->qbb s ev rec x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" \/f=strlit "get_storage" ->
cache_packet_word (set_locals ls(dec_clock x))msg watch) /\
(f=strlit "set_storage" ->receipt_write_packet_layout(set_locals ls(dec_clock x))msg watch).

Lemma packet_duties_from_reads {F}(start s:state 64 F) lower ev rec msg watch:
store_table_duties start lower s ev rec msg ->packet_store_sites s lower ev rec msg watch ->
packet_table_duties start lower s ev rec msg watch.
Proof.
intros Tables Sites h At E site f args x b ls rt v z In L Call Q En Run Time.
destruct(Tables h At E site f args x b ls rt v z In L Call Q En Run Time)as(Old & Current & _).
destruct(Sites h At E site f args x b ls rt v z In L Call Q En Run Time)as(Own & Write).
split;[|split;[|exact Write]].
- intro Is;exact(packet_read_owned _ _ _ _ _ (Old Is)(Own(or_introl Is))).
- intro Is;exact(packet_read_owned _ _ _ _ _ (Current Is)(Own(or_intror Is))).
Qed.
End Qz2e9e.

Module Qz2e9f.
Import Qz214d Qz214e.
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
Import Qz1ae5 Qz1cd5 Qz1f0e Qz1a70 Qz12c Qzd Qz2e78 Qz2e79 Qz200 Qz26 Qz1bc4 Qz1f41 Qzf38 Qz1e Qz2ef Qz30f Qz1d0 Qza0 Qzf0f Qz2e7b Qz2e75 Qz2e7c Qz2e9e Qz2e7f Qz1ba7 Qz1b21 Qza0f Qz1e3 Qzf Qz819 Qza12 Qz1029 Qz15 Qza01 Qz84f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Import ListNotations.

Definition high_cache_gap {F}(s:state 64 F) (msg:word 64) (frames:list(word 64*word 64)) :=
forall ws item,live_cache s ws item ->forall p r,List.In(p,r)frames ->
forall base len,relocated_segment s p base len ->
forall d size,instance_segments item d size ->w2n msg+176<=w2n d ->segment_apart base len d size.

Theorem packet_at_original input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first frames:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first frames ->high_cache_gap s msg frames ->
forall p r,List.In(p,r)frames ->forall base len,relocated_segment s p base len ->
forall watch,contained_word base len watch ->
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site x args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
cache_packet_word (set_locals ls(dec_clock x))msg watch.
Proof.
intros D start Sys (ev & rec & a & b & Fr & _ & _ & Stack & L) Head (X & RX & Bound) Clear
p r I base len Rel watch Cell h At E site x args ls Lex Here.
destruct(Bound p r I base len Rel)as(Own & High).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Sys)as(block & kb & Low & _ & BL & Key & Fit).
pose proof(proj1 L)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in BL;injection BL as <-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb))in Key.
change(2701131776<=w2n kb)in Low.
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Sys Head Key)
as(Order & ws & cache & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St & Lh).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u Visit.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Visit))as Hit.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Sys Hit)as(bs0 & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Hit),Bs in Hb;injection Hb as <-;exact Sk. }
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal (@globals _ _) E:globals h=globals s)).
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
pose proof(reservations_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
Mh Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All Ch x site args ls Lex Here X
(preserve_reservations_frame s h bs tx msg fence first E X RX))as Rc.
assert(Min:216<=w2n bs)by lia.
exists bs,tx,fence,first,X,base,len;refine(conj Min(conj Rc(conj Own(conj High(conj Cell _))))).
destruct(receipt_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
Mh Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All Ch x site args Lex Here)as(_ & Cx & _).
set(c:=set_locals ls(dec_clock x)).
pose proof(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)as Cc.
destruct(proj1 Cc)as(top & _ & _ & _ & _ & K & (_ & Sl) & _ & _ & B & V & Str & T).
intros hp w q (K' & (_ & Sl') & _ & _ & B' & V' & Str' & T').
change(FLOOKUP(globals c)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as <-.
assert(Eq:q=cache).
{ refine(reusable_address_unique c hp top q cache
(conj B'(conj V'(conj Str'(fresh_contents_reusable _ _ _ _ _ _ T'))))
(conj B(conj V(conj Str(fresh_contents_reusable _ _ _ _ _ _ T)))) _).
change(gas_cell c ws 32=panSem.Word(table_address q))in Sl';congruence. }
subst q;intros u m d size (-> & ->) Hit;destruct(proj2(proj2(Loc d size Hit)))as[Above|Below].
- exact(Clear ws cache (proj1 Cache) p r I base len Rel d size Hit Above).
- right;lia.
Qed.

Definition packet_store_write {F}(s:state 64 F) lower ev rec msg watch:=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
forall site args x body ls rt v z,
lreach (function_body guestFn_op_sstore)h site x ->calls_here site (strlit "set_storage") args ->qbb s ev rec x ->
Qz1d0.entry_call x (strlit "set_storage") args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
receipt_write_packet_layout(set_locals ls(dec_clock x))msg watch.

Lemma store_sites_with_original {F}(s:state 64 F) lower ev rec msg watch:
(forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site x args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
cache_packet_word (set_locals ls(dec_clock x))msg watch) ->
(forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall site args x body ls rt v z,lreach opcode h site x ->calls_here site(strlit "get_storage")args ->
Qz1d0.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(forall u ol,lreach opcode h original_phrase u ->cache_packet_word(set_locals ol(dec_clock u)) msg watch) ->
cache_packet_word(set_locals ls(dec_clock x))msg watch) ->
packet_store_write s lower ev rec msg watch ->
packet_store_sites s lower ev rec msg watch.
Proof.
intros Original Current Later h At Eq site f args x body ls rt v z Which Lex Here Frame En Run Low.
destruct Which as[<-|Rest].
- split;[intro;exact(Original h At Eq site x args ls Lex Here)|intro Bad;discriminate Bad].
- destruct Rest as[<-|[<-|[]]].
+ split;[|intro Bad;discriminate Bad].
intros _. apply(Current h At Eq site args x body ls rt v z Lex Here En Run Low).
intros u ol Visit;exact(Original h At Eq original_phrase u read_args ol Visit (conj eq_refl eq_refl)).
+ split;[intros[Bad|Bad];discriminate Bad|].
intros _;exact(Later h At Eq site args x body ls rt v z Lex Here Frame En Run Low).
Qed.
End Qz2e9f.

Module Qz2ea0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import extra.
Import Qz12c Qz12a Qzd Qz47d Qzb Qzc4 Qzd9f Qza0 Qzf Qz1e2 Qzc7 Qz171.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma payment_flag {F}(s:state 64 F) child w:
has_word s(strlit "child")child ->
eval s(Cmp asm.Equal(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=true ->
gas_cell s child 160=panSem.Word(n2w 0).
Proof.
intros Kid Test B;cbn[eval]in Test.
destruct(eval s(child_gas_load 160))as[[[err]| | ]|]eqn:Read;try discriminate Test.
change(Some(ValWord(if asm.word_cmp asm.Equal err(n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
cbn[asm.word_cmp]in Test;destruct(bool_decide(err=n2w 0))eqn:C in Test.
- apply bool_decide_spec in C;subst err.
exact(read_cell_word _ _ _ _ (Qzb.increment_eval s _ _ (n2w 160) Kid) Read).
- injection Test as <-;discriminate B.
Qed.

Lemma payment_clean_epilogue {F}(mid ep:state 64 F) child:
code mid=guest_table ->active_child mid child ->gas_cell mid child 160=panSem.Word(n2w 0) ->
evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid.
Proof.
intros C Active Flag Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock mid))in *.
cbv[function_body guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _(fun x y v H=>falls_through_sound p eq_refl x y _ H)Body)as(m & Choose & End)end.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-.

rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of Choose with context[eval en ?test]=>
change test with (Cmp asm.NotEqual(gas_load(strlit "ev")160)(panLang.Const(n2w 0))) in Choose end.
cbn[eval]in Choose.
destruct(eval en(gas_load(strlit "ev")160))as[[[err]| | ]|]eqn:Read;try discriminate Choose.
pose proof(read_cell_word _ _ _ _ (gas_address_eval en _ child 160 Active) Read)as E.
change(gas_cell mid child 160=panSem.Word err)in E;rewrite Flag in E;injection E as <-.
change(evaluate(panLang.Skip,en)=(None,m))in Choose.
rewrite evaluate_eqn in Choose;injection Choose as <-;reflexivity.
Qed.
End Qz2ea0.

Module Qz2ea1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qz80b Qz251f Qz251e Qz2520 Qz2044 Qz12c Qzd Qzb Qz96 Qz136 Qze0d Qzd9f Qz483 Qz1e Qz17aa Qz2ef Qz81c Qz1d0 Qza14 Qza1 Qz1a8b Qz18bb Qz1e3 Qzf20 Qz819 Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Lemma payment_reserved_query {F}(x:state 64 F)bs tx msg fence first key:
reserved_address_key x bs tx msg fence first key ->
exists wide,runtime_tables_owning x bs tx msg fence first wide /\owned_query 20 wide key.
Proof.
intros(Al & wide & Tables & Held);exists wide;split;[exact Tables|].
destruct Tables as(hp & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits key 24 Held)as(_ & _ & Bound);pose proof(w2n_lt hp).
split;[lia|];intros a(j & J & ->);exists key,24;split;[exact Held|].
unfold Qz819.contained_word;rewrite(query_cell_address key 20 j)by lia.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.div_mod(w2n key+j)8 ltac:(lia)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(lia));lia.
Qed.

Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
(* A nested creation can allocate its target after the outer message.
   Reserve that target only during the code update. *)
Definition payment_code_target (x:state 64 F):=exists key (wide:word 64->N->Prop),
has_word x(strlit "addr")key /\
runtime_tables_owning x bs tx msg fence first wide /\owned_query 20 wide key.

Definition payment_publications(root:prog 64):=forall x fin hp len v,
reached root entry(function_body guestFn_set_code)x ->
payment_code_target x ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
reg x /\caller_table_links x ->reg fin /\caller_table_links fin.

Definition payment_deposit_targets child:=exists pm key,
has_word entry(strlit "child")child /\has_word entry(strlit "msg")pm /\
gas_cell entry pm 32=Word key /\w2n child+280<=w2n(pm+n2w 32)%w /\
reserved_address_key entry bs tx msg fence first key.

Theorem payment_child_deposit (last:state 64 F) child r:
mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->
active_child entry child ->frame_record child ->
(forall v,r=Some(panSem.Return v) ->payment_deposit_targets child) ->
payment_publications (function_body guestFn_create_finish) ->evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->reg entry /\caller_table_links entry ->reg last /\caller_table_links last.
Proof.
intros M Owned Room Active ChildPlaced Targets Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s /\caller_table_links s).
assert(P0:P entry)by exact Init.
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s ((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I (R & W);split;[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
exact(payment_runtime_frame s t bs tx msg fence first owns h h (proj1 R) Fr W). }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as(pm & key & Ch & Ms & Cell & Above & Held).
destruct(normal_install_prefix entry last child pm ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
destruct(Heap _ P0)as(hp & H & Al & Cap).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(fee_then_install entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(install_high entry c x child _ Fee Gl High)as(_ & Keep).
unfold gas_cell in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_ & Roof & _);rewrite(frame_slot_offset child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:payment_code_target x).
{ destruct(payment_reserved_query entry bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:reg x).
{ refine(registered_table_heap_frame entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M (proj1 Init) Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(conj Rx(payment_runtime_frame entry x bs tx msg fence first owns _ _ (proj1(proj1 Init)) Step (proj2 Init))))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
apply(Move y last (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M Hit)));[| | |exact Py].
+ rewrite <-Back;exact(f_equal (@memory_globals _)Close).
+ rewrite D,<-(f_equal (@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+ rewrite B,<-(f_equal (@be _ _)Close:be done_=be y),Bi,(Qze0d.reached_byte_order _ _ _ _ Visit);reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(caught_deposit_prefix P child ChildPlaced Move Heap Transfer entry last err M (conj P0 Active) Run).
Qed.
End Registration.

Lemma payment_publications_reach {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop) root p y:
reached root entry p y ->payment_publications entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns root ->
payment_publications y lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p.
Proof.
intros Path All x fin hp len v Hit.
exact(All x fin hp len v(reached_trans _ _ _ _ _ _ Path Hit)).
Qed.
End Qz2ea1.

Module Qz2ea2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1c9c Qz102a.
Import Qz1029 Qz1c9b Qz1038 Qz18f Qz12c Qz30f Qzf Qzd Qzb.
Import Qz2073 Qz1c45 Qzd9f Qza0 Qz1d0.
Import extra.
Import Qz1a70 Qz2586 Qz2ea1.
Import Qz2ea0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Lemma payment_creation_caller {F}(e u:state 64 F) q args rec kind child pm:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 16=panSem.Word kind ->active_child e child ->
gas_cell e rec 40=panSem.Word pm ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "create_finish")args ->
kind=n2w 2 /\gas_cell e child 160=panSem.Word(n2w 0) /\state_frame u=state_frame e /\
args=[Var Local(strlit "msg");Var Local(strlit "child")] /\
has_word u(strlit "msg")pm /\has_word u(strlit "child")child.
Proof.
intros Cur Tag Active Field R Here.
destruct(decide(kind=n2w 2))as[Eq|Other].
2:{ exfalso;exact(Qz2073.message_no_create e u q args rec kind Cur Tag Other R Here). }
split;[exact Eq|].
pose proof(Qz1029.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;contradiction. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.

change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;unfold active_child in Active;rewrite Active in Ev0;injection Ev0 as <-.
lazymatch type of Ev3 with eval ?sn _=Some ?a =>
assert(T:a=ValWord pm)by(apply(record_value sn rec 40 pm a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3]) end.
subst v3.
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Br in Rb,Pb.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(k & Test2 & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
split.
{ lazymatch type of Test2 with eval ?sn _=Some _=>
refine(payment_flag sn child k _ Test2 Br2);
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end. }
adv Pa Ra Here.
destruct(lreach_first_step _ _ _ _ Ra)as[(-> & ->)|(p & s & Step & Sub)].
- split;[reflexivity|split;[exact(eq_sym(proj2 Here))|]].
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- inversion Step;subst;exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Sub Here)as I;vm_compute in I;exact I.
Qed.

Definition payment_creation_record {F}(e:state 64 F)bs tx msg fence first (child:word 64) rec:=
exists kind pm,gas_cell e rec 16=panSem.Word kind /\gas_cell e rec 40=panSem.Word pm /\
(kind=n2w 2 ->gas_cell e child 160=panSem.Word(n2w 0) ->exists key,gas_cell e pm 32=panSem.Word key /\
w2n child+280<=w2n(pm+n2w 32)%w /\reserved_address_key e bs tx msg fence first key).

Theorem payment_creation_at_finish {F}(e u:state 64 F) q args rec child bs tx msg fence first b ls rt:
code u=guest_table ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->active_child e child ->
payment_creation_record e bs tx msg fence first child rec ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "create_finish")args ->
Qz1d0.entry_call u(strlit "create_finish")args b ls rt ->
let call:=set_locals ls(dec_clock u)in
active_child call child /\payment_deposit_targets call bs tx msg fence first child.
Proof.
intros C Cur Active (kind & pm & Tag & Field & Held) R Here (vs & V & L & _) call.
destruct(payment_creation_caller e u q args rec kind child pm Cur Tag Active Field R Here)
as(Eq & Clean & Frame & -> & Message & Kid).
destruct(Held Eq Clean)as(key & Cell & Above & Own).
cbn[extra.OPT_MMAP eval]in V;rewrite Message,Kid in V;injection V as <-.
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
split;[change(active_child(state_frame u)child);rewrite Frame;exact Active|].
exists pm,key;split;[reflexivity|split;[reflexivity|]].
split;[change(gas_cell(state_frame u)pm 32=panSem.Word key);rewrite Frame;exact Cell|].
split;[exact Above|].
exact(reserved_address_key_keep e call bs tx msg fence first key
(preserve_reservations_frame e call bs tx msg fence first Frame) Own).
Qed.
End Qz2ea2.

Module Qz2ea3.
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

Import Qz22cc Qz1a70 Qz1a82 Qz231f Qz1f71 Qz12c Qz47d Qz474 Qz18e Qz96 Qz136 Qz36a Qzd9f Qza0 Qz2ea0 Qz2ea2 Qzf Qz2586 Qz9b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition payment_finish_frames {F}(en:state 64 F)bs tx msg fence first:=
exists child rec parent,active_child en child /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record child /\frame_record parent /\
payment_creation_record en bs tx msg fence first child rec.

Definition payment_created_head {F}(pre:state 64 F)bs tx msg fence first:=
forall child rec parent prev pm rest,
current_chain pre child rec ((parent,prev)::rest) ->
frame_link pre rec parent prev (n2w 2) pm ->
gas_cell pre child 160=panSem.Word(n2w 0) ->
exists key,gas_cell pre pm 32=panSem.Word key /\
w2n child+280<=w2n(pm+n2w 32)%w /\reserved_address_key pre bs tx msg fence first key.

(* In the only arm needing the target, frame_epilogue did not run
   state_restore. The key reservation therefore comes directly from pre. *)
Lemma payment_finish_head {F}(start pre a ep en:state 64 F)bs tx msg fence first:
code a=guest_table ->state_frame a=state_frame pre ->
banked_buffer_head start pre ->payment_created_head pre bs tx msg fence first ->
evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->state_frame en=state_frame ep ->
epilogue_protected a ep ->payment_finish_frames en bs tx msg fence first.
Proof.
intros C Same Bank Held Run Test Entry Protected.
pose proof(epilogue_trans pre a en(epilogue_frame pre a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as Through.
destruct(selected_parent start pre ep en Bank Test Entry Through)
as(child & rec & parent & prev & kind & pm & rest & Chain & Link & _ & Fc & _ & _ & _ & Fp & _ & Act & Cur & Par & _ & Kind & Message).
exists child,rec,parent;refine(conj Act(conj Cur(conj Par(conj Fc(conj Fp _))))).
exists kind,pm;refine(conj Kind(conj Message _)).
intros Eq Clean;subst kind.
assert(Zero:gas_cell pre child 160=panSem.Word(n2w 0)).
{ unfold gas_cell in Clean;rewrite(proj1 Through)in Clean;[exact Clean|].
change(w2n heap_limit)with scratchStart.
destruct Fc as(Low & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(A:active_child a child)by(change(active_child(state_frame a)child);rewrite Same;exact(proj1 Chain)).
assert(Z:gas_cell a child 160=panSem.Word(n2w 0))by(change(gas_cell(state_frame a)child 160=panSem.Word(n2w 0));rewrite Same;exact Zero).
pose proof(eq_trans Entry(eq_trans(payment_clean_epilogue a ep child C A Z Run) Same))as Frame.
destruct(Held child rec parent prev pm rest Chain Link Zero)as(key & Cell & Above & Al & Own).
exists key;split;[exact(eq_trans(f_equal(fun z:state 64 F=>gas_cell z pm 32) Frame) Cell)|].
split;[exact Above|exact(reserved_address_key_keep pre en bs tx msg fence first key
(preserve_reservations_frame pre en bs tx msg fence first Frame)(conj Al Own))].
Qed.
End Qz2ea3.

Module Qz2ea4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz21dd Qz22cc Qz232e Qz12c Qz13e7 Qz13e2 Qz96 Qz206 Qz207 Qz36a Qzd9f Qzf58 Qz70 Qz13b8 Qz2ea3 Qz782 Qz352 Qz363 Qz1b1f.
Import Qz2586.
Open Scope N_scope.
Local Opaque evaluate.

Section Targets.
Context {F:Type}(bs tx msg fence first:word 64).
Local Abbreviation S:=(state 64 F).

Definition payment_saved_key (s:S) p r:=
gas_cell s r 16=panSem.Word(n2w 2) ->
forall pm,gas_cell s r 40=panSem.Word pm ->
exists key,gas_cell s pm 32=panSem.Word key /\
w2n (p:word 64)+280<=w2n(pm+n2w 32)%w /\created_key s bs tx msg fence first key.

Definition payment_key_stack (s:S):=
forall ev rec tail,current_chain s ev rec tail ->
forall p r,List.In(p,r)((ev,rec)::tail) ->payment_saved_key s p r.

Lemma payment_active_key s:payment_key_stack s ->payment_created_head s bs tx msg fence first.
Proof.
intros Keys child rec parent prev pm rest Chain (_ & _ & Tag & Field) _.
destruct(Keys child rec _ Chain child rec (or_introl eq_refl) Tag pm Field)as(key & Addr & Gap & Al & _ & Held).
exists key;exact(conj Addr(conj Gap(conj Al Held))).
Qed.

Lemma payment_key_seed (s:S):root_structure s ->payment_key_stack s.
Proof.
intros(e & r & E & R & Tag) ev rec tail (A & B & Ch).
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root s e r Tag))as Eq.
injection Eq as ->;intros p q [Z|[]] T;injection Z as <- <-.
rewrite Tag in T;discriminate T.
Qed.

Lemma payment_key_chain (s:S) ev rec tail:
current_chain s ev rec tail ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->payment_saved_key s p r) ->payment_key_stack s.
Proof.
intros (A & B & Chain) Good e r fs (E & R & Other).
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Chain _ Other)as Eq;injection Eq as <-;exact Good.
Qed.

Lemma payment_key_observed (s t:S) ev rec tail root stack:
nested_frames root stack ((ev,rec)::tail) ->observed_equal s t ev rec ->
preserves_regions s t bs tx msg fence first ->
forall p r,List.In(p,r)((ev,rec)::tail) ->payment_saved_key s p r ->payment_saved_key t p r.
Proof.
intros N Obs Pass p r I Old Tag pm Field.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
assert(Keep:forall i,List.In i link_offsets ->gas_cell t r i=gas_cell s r i)
by(intros i W;exact(Obs _ (Links (p,r) I i W))).
rewrite Keep in Tag,Field by(cbn;tauto).
destruct(Old Tag pm Field)as(key & Cell & Above & Held).
exists key;split;[|exact(conj Above(created_key_regions s t bs tx msg fence first key Pass Held))].
unfold gas_cell;rewrite Obs;[exact Cell|].
pose proof(nested_pair_gap _ _ _ N ev rec (or_introl eq_refl)).
assert(High:w2n ev+280<=w2n(pm+n2w 32)%w).
{ destruct I as[E|J];[now injection E as <- <-|].
pose proof(proj1(nested_records_above _ _ _ _ _ N p r J)).
pose proof(nested_pair_gap _ _ _ N p r (or_intror J));lia. }
split;[now right|intro Eq];rewrite Eq in High.
rewrite frame_slot_offset in High by(pose proof(w2n_lt ev);lia);lia.
Qed.

Lemma payment_key_local (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
active_child t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal s t ev rec ->preserves_regions s t bs tx msg fence first ->
payment_key_stack s ->payment_key_stack t.
Proof.
intros C N A R Obs Pass Old.
pose proof(proj1(nested_link_cells _ _ _ _ _ N))as Links.
apply(payment_key_chain t ev rec tail(conj A(conj R(transport_spill_links s t ev rec _ _ (proj2(proj2 C)) Links Obs)))).
intros p r I;exact(payment_key_observed s t ev rec tail root stack N Obs Pass p r I (Old ev rec tail C p r I)).
Qed.

Lemma payment_key_pop (s t:S) child top parent prev tail root stack:
current_chain s child top ((parent,prev)::tail) ->nested_frames root stack ((parent,prev)::tail) ->
current_chain t parent prev tail ->observed_equal s t parent prev ->
preserves_regions s t bs tx msg fence first ->payment_key_stack s ->payment_key_stack t.
Proof.
intros C N Ct Obs Pass Old;apply(payment_key_chain _ _ _ _ Ct).
intros p r I;exact(payment_key_observed s t parent prev tail root stack N Obs Pass p r I (Old child top _ C p r (or_intror I))).
Qed.

Lemma payment_key_push (s t:S) ev rec tail root stack child top:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
current_chain t child top ((ev,rec)::tail) ->observed_equal s t ev rec ->
preserves_regions s t bs tx msg fence first ->payment_saved_key t child top ->
payment_key_stack s ->payment_key_stack t.
Proof.
intros C N Ct Obs Pass New Old;apply(payment_key_chain _ _ _ _ Ct).
intros p r [Eq|I];[injection Eq as <- <-;exact New|].
exact(payment_key_observed s t ev rec tail root stack N Obs Pass p r I (Old ev rec tail C p r I)).
Qed.

(* Only iterations returning to an enabled loop head need the reservation.
   The final iteration can release the message and all suspended targets. *)


End Targets.
End Qz2ea4.

Module Qz2ea5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206 Qz207 Qzf58 Qz70 Qz2c4 Qz2df Qzeb Qz1d0 Qza0 Qzf Qz6f Qz9e8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
(* Every earlier enabled iteration in the same execution already returned
   the live invariant. A later site can use those states without assuming
   preservation for arbitrary starts or subsequent iterations. *)
Inductive live_history {F}(Live:state 64 F->Prop)(s:state 64 F):state 64 F ->Prop:=
| history_entry:live_history Live s (initial_frames s)
| history_next x y:live_history Live s x ->Qzf58.driver_prefix s x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
Live x ->(enters_loop frame_guard y=true ->Live y) ->live_history Live s y.

Theorem history_continuing_invariant {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,state_frame y=state_frame x ->Live x ->Live y) ->
(forall x y:state 64 F,state_frame y=state_frame x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,(exists pre,Qzf58.driver_prefix s pre /\live_history Live s pre /\enters_loop frame_guard pre=true /\x=dec_clock pre) ->reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->
source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->Live x ->
Result y /\(enters_loop frame_guard y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(source_work_total statement_steps driver s)as(k & W).
destruct(run_frames_trace s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->Qzf58.driver_prefix s u ->live_history Live s u ->reached driver s frame_loop u ->Result u ->(enters_loop frame_guard u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact Before|].
destruct(frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step (dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl)))) Inside Iter Cost ltac:(lia) (Lf x (dec_clock x) eq_refl (More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter (More On) L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter (or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace (prefix_entry s) (history_entry Live s) (reaches_frame_loop s));[exact(Rf s (initial_frames s) eq_refl R0)|intros _;exact(Lf s (initial_frames s) eq_refl L0)].
Qed.
End Qz2ea5.

Module Qz2ea6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qzb Qz200 Qz206 Qz1e Qz2c4 Qz2ef Qz1928 Qz1d0 Qz1a8b Qz18bb Qz18c0 Qzf Qz1a0 Qzdfe Qz18b3 Qz13fd.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition payment_origin (Live:state 64 F->Prop) (s a:state 64 F) lower:=exists pre,
Qzf58.driver_prefix s pre /\enters_loop frame_guard pre=true /\
lower+1<=clock pre /\state_frame a=state_frame pre /\live_history Live s pre.

Definition payment_driver_sites(s:state 64 F)lower :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin L s a lower ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->payment_origin L s a lower ->L a ->L b).

Lemma payment_below_heap a out hp:
mapped a ->owns packet bytes ->w2n msg+176<=w2n packet ->
memaddrs out=memaddrs a ->be out=be a ->heap_ptr_at a hp ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->G a ->G out.
Proof.
intros Ma Owned Room Dom Byte H Keys Words (Reg & Links).
pose proof(proj1 Reg)as(h & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
+ refine(registered_table_heap_frame a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(payment_runtime_frame a out bs tx msg fence first owns hp hp (proj1 Reg) Frame Links).
Qed.

Theorem payment_driver_return(s t:state 64 F)rv lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
L s ->payment_driver_sites s lower ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Init (Finish & Other) Run Time.
assert(Gf:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W). }
assert(Lf:forall x y,state_frame y=state_frame x ->L x ->L y).
{ intros x y E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
apply(history_continuing_invariant L G s t rv lower Lf Gf Init (proj1 Init));[|exact Run|exact Time].
intros x y j (pre & Prefix & History & On0 & ->) At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(frame_loop_enter _ On0)as(w & _ & _ & Pos);lia. }
destruct(iteration_launch_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- assert(Origin:payment_origin L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin (Lf _ _ Frame Before))as(Z & [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact Z]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(priced_stack_at a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
split;[exact(payment_below_heap a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End Qz2ea6.

Module Qz2ea7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qz1c6d Qz21dd Qz23b8 Qz23ba Qz2378 Qz22cc Qz2447 Qz240a Qz1a70 Qz23a2 Qz1f71 Qz12c Qz13e7 Qz13e2 Qz36a Qzd9f Qz13b8 Qz1c59 Qz1d0 Qza0 Qz2ea4 Qz352 Qz363.
Import Qz2586.
Open Scope N_scope.
Local Opaque evaluate.

Lemma payment_key_frame {F}(s t:state 64 F)bs tx msg fence first:
state_frame t=state_frame s ->payment_key_stack bs tx msg fence first s ->payment_key_stack bs tx msg fence first t.
Proof.
intros Frame Keep ev rec tail (A & B & Ch) p r I Tag pm Field.
pose proof(f_equal (@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal (@globals _ _)Frame:globals t=globals s)in A,B.
pose proof(spill_chain_memory t s _ _ _ (eq_sym Mem) Ch)as Sp.
unfold gas_cell in Tag,Field;rewrite Mem in Tag,Field.
destruct(Keep ev rec tail(conj A(conj B Sp))p r I Tag pm Field)as(key & Cell & Gap & Held).
exists key;split;[unfold gas_cell;now rewrite Mem|].
exact(conj Gap(created_key_keep s t bs tx msg fence first key
(preserve_reservations_frame s t bs tx msg fence first Frame) Held)).
Qed.

Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs tx msg fence first:word 64).
Local Abbreviation Keys:=(payment_key_stack bs tx msg fence first).










Lemma payment_key_return (start s t:S) child top parent prev tail:
banked_buffer_head start s ->current_chain s child top ((parent,prev)::tail) ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
observed_equal s t parent prev ->preserves_regions s t bs tx msg fence first ->
Keys s ->Keys t.
Proof.
intros (ev & r & fs & root & stack & Ex & N & Spill & _) Chain.
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold active_child in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(chain_determined _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.

intros Act Cur Obs Pass Old.
refine(payment_key_pop bs tx msg fence first s t child top parent prev tail root stack0 Chain Sub _ Obs Pass Old).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest & L);injection L as <- <- <-.
exact(transport_spill_links s t parent prev _ _ More (proj1(nested_link_cells _ _ _ _ _ Sub)) Obs).
Qed.



End Switch.
End Qz2ea7.

Module Qz2ea8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1f62 Qz1f72 Qz1f71 Qz13e8 Qz206 Qz207 Qzfc5 Qzf58 Qz70 Qz2c4 Qz2df Qz7ca Qzeb Qz2018 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qz2ea4 Qz1e33 Qzf Qz1feb Qz15 Qz6f.
Import Qz2ea5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Carry both facts only while this invocation stays above the cut.
   No banked_prefixes assumption about the entire execution is needed. *)
Definition payment_key_steps {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Definition payment_companion_steps {F}(start head:state 64 F) cut bs tx msg fence first (Live I:state 64 F->Prop) :=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->I x ->I y.
End Qz2ea8.

Module Qz2ea9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b7d Qz201a Qz201d BBPc Qz1f71 Qz45f Qz1418 Qz13eb Qz13e3 Qz206 Qz207 Qz203 Qz26 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz17aa Qz2ef Qz1c59 Qz7ca Qz7cd Qzeb Qz1928 Qz1c06 Qz1d0 Qz2ea8 Qz2ea4 Qz2ea7 Qz1e3 Qzf Qz15 Qz6f Qz2020 Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Theorem payment_bank_keys {F}(start s t:state 64 F)bs tx msg fence first hp j:
mapped s ->banked_buffer_head start s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
payment_key_stack bs tx msg fence first s ->
payment_key_stack bs tx msg fence first t \/unplaced_iteration s t j.
Proof.
intros M (ev & rec & tail & root & stack & Live & Nest & Spill & _) H Max Run W Old.
destruct(frame_iteration_split s t j(proj1 M)Run W)as[Finish|(pc & u & b & k & Pc & Fetch & Call & Grade & End & Cost)].
{ right;now left. }
destruct(extended_bank_byte(w2n b))eqn:Cb;[left|right;right;exists pc,b;auto].
set(en:=frame_call_state(before_selection s)pc)in *.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Live)as Low.
pose proof(executing_stack_data s en ev rec eq_refl Live)as Entry.
destruct(extended_bank_byte_frame en u ev rec hp (w2n b) Cb Fetch M Fr Low Gap H Max Entry Call)as(Next & Obs).
destruct(priced_dispatch_footprint en u ev rec hp b (or_introl(bank_priced b Cb)) Fetch M Fr Low Gap (proj1 Entry) H Max Call)
as(_ & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Be & _).
pose proof(proj1 Next)as(Et & Ct & _).
pose proof(proj1 Entry)as(E & C & _).
refine(payment_key_frame u t bs tx msg fence first End _).
refine(payment_key_local bs tx msg fence first en u ev rec tail root stack
(conj E(conj C(spill_chain_memory s en ev rec _ eq_refl Spill))) Nest Et Ct Obs _
(payment_key_frame s en bs tx msg fence first eq_refl Old)).
intros owns R;exists owns;split;[|auto].
pose proof R as(h & os & fs & ws & Ptr & Al & _).
assert(He:heap_ptr_at en hp)by exact H.
unfold heap_ptr_at in Ptr,He;rewrite He in Ptr;injection Ptr as <-.
refine(reserved_tables_across_older_frame en u bs tx msg fence first hp hp owns R H _ Al
(conj(N.le_refl _)Max) _ _ D Be Keep).
- unfold heap_ptr_at;rewrite Keys;[exact He|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.

Definition payment_unplaced_steps {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
unplaced_iteration(dec_clock x)y j ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_placed_sound input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
payment_unplaced_steps start head lower bs tx msg fence first Inv ->
payment_key_steps start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(classic(unplaced_iteration(dec_clock x)y j))as[Rest|Placed].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
split.
- refine(bb_dispatch_step5 input ctxt s0 k lower head x y j D U P At Past On Run Cut Bank W _ _).
+ intros pc u op a Pc Site Body End Fetch _ Miss Live.
assert(Check:extended_bank_byte(w2n op)=true).
{ destruct(extended_bank_byte _)eqn:E;[reflexivity|exfalso;apply Placed;right;exists pc,op;auto]. }
assert(Ex:w2n op=231 \/w2n op=232).
{ apply(extended_split op Check);intros[Test|Range];apply Miss;[left;left;exact Test|right;exact Range]. }
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
* exact(extended_swap_keeps_buffer false a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
* exact(extended_swap_keeps_buffer true a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
+ intros [[[Cases _] _] _];exfalso;apply Placed.
destruct Cases as[[Cl|[Cases _]] _];[now left|].
destruct Cases as[Done|(pc & b & Pc & Fetch & Bad & _)];[now left|right;exists pc,b;auto].
- pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia))
as(hp & fp & sp & (H & _) & _ & Max & _).
destruct(payment_bank_keys start(dec_clock x)y bs tx msg fence first hp j
(path_mapped _ _ _ _ M Visit)(bb_tick start x Bank) H Max Run W
(payment_key_frame x(dec_clock x)bs tx msg fence first eq_refl Keys))as[End|Fail].
+ exact End.
+ contradiction.
Qed.
End Qz2ea9.

Module Qz2eaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c01 Qz2022 BBPc Qz20a3 Qz1f71 Qz11c1 Qz1c04 Qz1418 Qz13eb Qz13e3 Qz200 Qz274 Qz206 Qz207 Qz136 Qz203 Qzd9f Qzfc5 Qz26 Qz13d6 Qz201e Qz1bf1 Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz47f Qz2df Qz2ef Qz1c59 Qz7ca Qzeb Qz1928 Qz1c06 Qz1d0 Qz2ea9 Qz2ea4 Qz2ea7 Qz1cb4 Qz1e3 Qzf Qz15 Qz6f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Lemma payment_small_dispatch input ctxt s0 k a u ev rec (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
w2n op=86 \/w2n op=87 \/w2n op=53 ->
mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
placed_frame_buffer a ev ->evaluate(frame_dispatch_call,a)=(None,u) ->
bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros D start Site Fetch Byte M Fr Gap Live Buf Run.
assert(Entry:active_buffered_frame a)by(exists ev,rec;exact(conj Fr(conj Gap(conj(proj1 Live)Buf)))).
assert(Both:bank_words a u ev rec /\active_buffered_frame u).
{ pose proof Fetch as F0;unfold w2w in Fetch.
destruct Byte as[Eq|[Eq|Eq]];rewrite Eq in Fetch.
- exact(conj(jump_frame_banks false a u ev rec Fetch M Fr Gap Live Run)
(jump_keeps_buffer false a u M Fetch Run Entry)).
- exact(conj(jump_frame_banks true a u ev rec Fetch M Fr Gap Live Run)
(jump_keeps_buffer true a u M Fetch Run Entry)).
- exact(conj(calldata_frame_bank input ctxt s0 k a u ev rec D Site Fetch M Fr Gap Live Run)
(arithmetic_family_keeps_buffer input ctxt s0 k a u op D Site F0 ltac:(rewrite Eq;right;now left) M Run Entry)). }
destruct Both as(B & p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact(conj B Out).
Qed.

Definition payment_after_calldata {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
after_calldata_cases(dec_clock x)y j ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_small_steps input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
payment_after_calldata start head lower bs tx msg fence first Inv ->
payment_unplaced_steps start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.

intros Bad.
destruct(classic(after_calldata_cases(dec_clock x)y j))as[Rest|Small].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(NC:~cleanup_step(dec_clock x)y j)by(intro H;apply Small;now left).
destruct Bad as[C|(pc & b & Pc & Fetch & Check)];[contradiction|].
assert(Byte:w2n b=86 \/w2n b=87 \/w2n b=53).
{ destruct(classic(w2n b=86 \/w2n b=87 \/w2n b=53))as[Yes|N];[exact Yes|exfalso];apply Small;right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(payment_small_dispatch input ctxt s0 k _ u ev rec b D Site Fetch Byte Ma Fr Gap Live Buf Call).
- pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2df.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(iteration_launch_results_pc _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q & u & Q & Site & Call & ->)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(payment_small_dispatch input ctxt s0 k a u ev rec b D Site Fetch Byte Ma Fr Gap Entry Buf Call)
as((End & Obs) & _).
pose proof(proj1 End)as(Et & Ct & _);pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u (leave_dispatch(dec_clock x)u pc) bs tx msg fence first eq_refl _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest Et Ct Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
assert(Pr:priced_stack_at a b).
{ left;right;right;right;destruct Byte as[J|[J|J]];[right;left;exists false|right;left;exists true|left];exact J. }
intros owns R;exists owns;split;[|auto].
exact(proj1(placed_runtime a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr
(executing_stack_floor a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End Qz2eaa.

Module Qz2eab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2022 Qz1bfd Qz1c00 Qz1c72 Qz21dd Qz20a3 Qz20b0 Qz1f71 Qz1c04 Qz1418 Qz13eb Qz13e3 Qz200 Qz274 Qz206 Qz207 Qz136 Qz203 Qzc4 Qzd9f Qz26 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz2df Qz2ef Qz1c59 Qz7ca Qzeb Qz1c02 Qz1d0 Qza0 Qz2eaa Qz2ea4 Qz2ea7 Qz1e3 Qzf Qz15 Qz6f Qz1c70.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Definition payment_read_byte (b:word 8):=read_arithmetic b \/w2n b=64 \/w2n b=92.

Lemma payment_arithmetic_step input ctxt s0 k lower head x y j pc (b:word 8)
bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->Qzf58.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
payment_read_byte b ->
(forall a u,state_frame a=state_frame x ->reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
preserves_regions a u bs tx msg fence first) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar Pass.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Member:List.In(w2n b)buffer_or_arithmetic_bytes).
{ destruct Ar as[[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]]|[->| ->]];unfold buffer_or_arithmetic_bytes;cbn[List.In];tauto. }
assert(Watch:forall u ev rec,let a:=frame_call_state(before_selection(dec_clock x))pc in
reached Qz15.entry_call start frame_dispatch_call a ->mapped a ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->evaluate(frame_dispatch_call,a)=(None,u) ->bank_words a u ev rec).
{ intros u ev rec a Caller M0 Fr Gap L Call.
destruct Member as[B|[B|Arith]].
- change(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
exact(tload_frame_bank input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- change(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
exact(calldata_frame_bank input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- assert(C:priced_arithmetic_byte(w2w b)=true)by(exact(proj1(forallb_forall _ _) arithmetic_bank_bytes (w2n b) Arith)).
exact(arithmetic_frame_banks input ctxt s0 k _ u ev rec (w2w b) D Caller C Fetch M0 Fr Gap L Call). }
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
pose proof(Watch u ev rec Site Ma Fr Gap Live Call)as B.
split;[exact B|].
destruct(arithmetic_family_keeps_buffer input ctxt s0 k _ u b D Site Fetch
Member Ma Call
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 Live)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact Out.
- pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2df.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(q & u & byte & cost & Q & _ & Call & _ & End & _)];[contradiction|].
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(executing_stack_floor a ev rec Entry)as Small.
destruct(Watch u ev rec Site Mi Fr Gap Entry Call)
as((Et & More) & Obs).
pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u y bs tx msg fence first End _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest (proj1 Et)(proj1(proj2 Et)) Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
exact(Pass a u eq_refl Site Fetch Call).
Qed.

Import HostMemory.
Definition payment_after_arithmetic {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
extended_bank_byte(w2n b)=false /\w2n b<>86 /\w2n b<>87 /\w2n b<>53 /\~payment_read_byte b) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_arithmetic_steps input ctxt s0 k lower head bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
(forall x a u (b:word 8),Live x ->payment_read_byte b ->state_frame a=state_frame x ->
reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
preserves_regions a u bs tx msg fence first) ->
payment_after_arithmetic start head lower bs tx msg fence first Live ->
payment_after_calldata start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Pass Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data)];[contradiction|].
destruct(classic(payment_read_byte b))as[Ar|Not].
- exact(payment_arithmetic_step input ctxt s0 k lower head x y j pc b bs tx msg fence first
D U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar (fun a u=>Pass x a u b Lx Ar)).
- apply Other;right;exists pc,b;tauto.
Qed.
End Qz2eab.

Module Qz2eac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c6f BBCopy Qz20a3 Qz20e4 Qz1a70 Qz1f71 Qz202b Qz45f Qz1418 Qz13eb Qz13e3 Qz45e Qz200 Qz274 Qz206 Qz207 Qz136 Qz203 Qzc4 Qzd9f Qzfc5 Qz26 Qz13d6 Qz202d Qz2084 Qzf58 Qz70 Qz1e Qz202c Qz2c4 Qz1c82 Qz1c17 Qz1c22 Qz13b8 Qz2df Qz2029 Qz2ef Qz1c59 Qz7ca Qz7cd Qzeb Qz1c02 Qz1d0 Qz2eab Qz2ea4 Qz2ea7 Qz1e3 Qzf20 Qzf Qz15 Qz6f Qz1429 Qz1a0 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Lemma payment_memory_bank input ctxt s0 k a u v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
read_memory_code a v ->eval a frame_opcode_fetch=Some(ValWord(n2w v)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->mapped a ->guest_arenas a ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(executing_stack_floor a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- exact(keccak_dispatch_banks input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena
(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site) Body).
- destruct(copy_cells a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ exact(copy_dispatch_banks input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(copy_dispatch_banks input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(rdc_dispatch_banks input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(mcopy_dispatch_banks input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(mload_dispatch_bank a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(mload_keeps_buffer a u Ma Arena Fetch Body
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact Out.
- exact(output_dispatch_banks input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(checked_store_fields a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ exact(store_op_dispatch_bank_in_range true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas (or_introl Cap) Align Roof Body).
+ exact(store_op_dispatch_bank_in_range false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas (or_introl Cap) Align Roof Body).
Qed.

Lemma payment_memory_step input ctxt s0 k lower head x y j pc (b:word 8)
bs tx msg fence first (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->Qzf58.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
~cleanup_step(dec_clock x)y j ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
read_memory_code (frame_call_state(before_selection(dec_clock x))pc)(w2n b) ->
w2n sponge_frontier<=w2n bs ->runtime_tables_owning x bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge R Prefix.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(payment_memory_bank input ctxt s0 k _ u (w2n b) ev rec D M Site Test Fetch Call Ma Arena Live Buf Fr Gap).
- pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Visit.
destruct(Qz2df.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(frame_iteration_split _ _ _ (proj1 Mi) Run W)as[Finish|(q & u & byte & cost & Q & _ & Call & _ & End & _)];[contradiction|].
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(executing_stack_floor a ev rec Entry)as Small.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:guest_arenas a)by exact(consumer_arenas start x frame_loop lower M(declaration_base _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(proj1(payment_memory_bank input ctxt s0 k a u (w2n b) ev rec D M Site Test Fetch Call Mi Arena Entry Buf Fr Gap))
as((Et & More) & Obs).
pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u y bs tx msg fence first End _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest (proj1 Et)(proj1(proj2 Et)) Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
pose proof(preserve_reservations_frame x a bs tx msg fence first eq_refl owns R)as Ra.
pose proof Ra as(hp & old & fresh & warm & Hp & Al & Max & _).
destruct(memory_read_interval input ctxt s0 k a u (w2n b) ev rec hp D Site Test
(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site) Mi Arena Entry Buf Fetch Fr Small Gap Hp Max Call)
as(_ & Ks & Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
intros extra T;exists extra;split;[|auto].
refine(arith_runtime a u bs tx msg fence first extra owns(w2n bs)T Ra Prefix (N.le_refl _) _ _ _ Dom Be _).
+ apply Ks;cbn;tauto.
+ apply Ks;cbn;tauto.
+ apply Ks;cbn;tauto.
+ intros h H addr Low Bound;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;apply Keep;lia.
Qed.

Import HostMemory.
Definition payment_after_memory {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
extended_bank_byte(w2n b)=false /\w2n b<>86 /\w2n b<>87 /\w2n b<>53 /\~payment_read_byte b /\
~read_memory_code (frame_call_state(before_selection(dec_clock x))pc)(w2n b)) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Theorem payment_memory_steps input ctxt s0 k lower head bs tx msg fence first (Live:state 64 HostMemory.HostMemory->Prop) (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns) ->
payment_after_memory start head lower bs tx msg fence first Live ->
payment_after_arithmetic start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Sponge Prefix Tables Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data & Ar)];[contradiction|].
destruct(classic(read_memory_code (frame_call_state(before_selection(dec_clock x))pc)(w2n b)))as[Test|Not].
- exact(payment_memory_step input ctxt s0 k lower head x y j pc b bs tx msg fence first owns
D U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge (Tables x Lx) Prefix).
- apply Other;right;exists pc,b;tauto.
Qed.
End Qz2eac.

Module Qz2ead.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c01 Qzeec BBPc Qz20a3 Qz20e4 Qz1d88 Qz20b0 Qz1f71 Qz1418 Qz13eb Qz13e3 Qz200 Qz274 Qz206 Qz207 Qz136 Qz203 Qzc4 Qzd9f Qzfc5 Qz26 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz47f Qz2df Qzeeb Qz2ef Qz1c59 Qz7ca Qzeb Qzf1d Qz1928 Qz1c06 Qz1d0 Qz2ea4 Qz2ea7 Qz2eac Qz1e3 Qzf Qz2024 Qz1fe9 Qz1925 Qz15 Qz6f Qzf40.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Lemma payment_rejected {F}(a u:state 64 F) ev rec (b:word 8):
early_dispatch_exit a b \/short_stack_at a b ->
eval a frame_opcode_fetch=Some(ValWord(w2w b)) ->
mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
placed_frame_buffer a ev ->evaluate(frame_dispatch_call,a)=(None,u) ->
bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros [Early|Short] Fetch M Fr Gap L Buf Call.
- exact(conj(early_bank a u ev rec b Early Fetch M Fr Gap L Call)
(early_buffer a u ev rec b Early Fetch M Fr Gap L Buf Call)).
- pose proof Short as(other & Active & Test).
pose proof(proj1(proj1 L))as Ev;unfold active_child in Active,Ev;rewrite Ev in Active;injection Active as <-.
pose proof(short_operand_dispatch_bank a u ev rec b M Fr Gap L Test Fetch Call)as B.
split;[exact B|].
destruct(short_keeps_buffer a u b M Short Fetch Call
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact Out.
Qed.

Lemma payment_unpriced_byte (b:word 8):
extended_bank_byte(w2n b)=false ->w2n b<>86 ->w2n b<>87 ->w2n b<>53 ->~priced_stack_opcode b.
Proof.
intros Bad J Ji Data.
unfold extended_bank_byte,swap_byte_check,placed_byte_check in Bad.
repeat rewrite orb_false_iff in Bad.
repeat rewrite N.eqb_neq in Bad.
destruct Bad as((Ex & Sw) & NotSwap & Push & Effect).
intros [C|[P|[S|[D|[([] & Jump)|([] & X)]]]]].
- change(opcode_effect_check stack_effect 3(w2w b)=false)in Effect;congruence.
- apply andb_false_iff in Push;destruct Push as[H|H];apply N.leb_gt in H;lia.
- apply andb_false_iff in NotSwap;destruct NotSwap as[H|H];apply N.leb_gt in H;lia.
- contradiction.
- exact(Ji Jump).
- exact(J Jump).
- exact(Sw X).
- exact(Ex X).
Qed.

Import HostMemory.
Definition payment_after_rejection {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
let a:=frame_call_state(before_selection(dec_clock x))pc in
~priced_stack_at a b /\read_writer a(w2n b) /\~read_memory_code a(w2n b) /\
reached driver head frame_dispatch_call a /\
exists u,evaluate(frame_dispatch_call,a)=(None,u) /\y=leave_dispatch(dec_clock x)u pc) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
Theorem payment_rejected_steps input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start driver head ->
payment_after_rejection start head lower bs tx msg fence first Inv ->
payment_after_memory start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.

intros Cases;specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data & Ar & Read)];[contradiction|].
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(buffer_prefix_reached head x Past)as Visit.
destruct(Qz2df.frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Inside))as Mi.
destruct(iteration_launch_results_pc _ head(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q & u & Q & Site & Call & End)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
destruct(classic(early_dispatch_exit a b \/short_stack_at a b))as[Reject|OK].
2:{ assert(No:~priced_stack_at a b)by(intros [Price|R];[exact(payment_unpriced_byte b Bad J Ji Data Price)|contradiction]).
pose proof(pending_read_byte a b (fun H=>Ar(or_introl H)) (fun H=>Ar(or_intror(or_introl H)))
(fun H=>Ar(or_intror(or_intror H))) No)as K.
apply Other;right;exists pc,b.
exact(conj Pc(conj Fetch(conj No(conj(memory_partition a _ Read K)(conj Read(conj Site(ex_intro _ u(conj Call End)))))))). }
split.
- refine(packet_buffer_dispatch input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros v Here E Ma Arena ev rec Live Buf Fr Gap.
exact(payment_rejected a v ev rec b Reject Fetch Ma Fr Gap Live Buf E).
- subst y.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_data x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Site))as Ma.
destruct(payment_rejected a u ev rec b Reject Fetch Ma Fr Gap Entry Buf Call)
as((End & Obs) & _).
pose proof(proj1 End)as(Et & Ct & _);pose proof(proj1 Entry)as(E & Cur & _).
refine(payment_key_frame u (leave_dispatch(dec_clock x)u pc) bs tx msg fence first eq_refl _).
refine(payment_key_local bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(spill_chain_memory x a ev rec _ eq_refl Spill))) Nest Et Ct Obs _
(payment_key_frame x a bs tx msg fence first eq_refl Keys)).
assert(Pr:priced_stack_at a b)by(now right).
intros owns R;exists owns;split;[|auto].
exact(proj1(placed_runtime a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr
(executing_stack_floor a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End Qz2ead.

Module Qz2eae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20e4 Qz20af Qz20b0 Qz1f71 Qz12c Qz200 Qz274 Qz206 Qz207 Qz203 Qzc4 Qzd9f Qz1923 Qzf58 Qz70 Qz2c4 Qz47f Qzeb Qz1928 Qz1d0 Qza0 Qza1 Qz2ea6 Qz2ea4 Qz2ea5 Qz2ead Qzf Qz6f Qz352 Qz1429.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Definition payment_history {F}(Live:state 64 F->Prop) head x:=Live x /\live_history Live head x.

Lemma payment_history_lift {F}(Live:state 64 F->Prop) head x:
live_history Live head x ->live_history (payment_history Live head) head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run (conj La H) _).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.

Definition payment_writer_keys {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j \/exists pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
let a:=frame_call_state(before_selection(dec_clock x))pc in
~priced_stack_at a b /\List.In(w2n b)packet_writers /\~read_memory_code a(w2n b) /\
reached driver head frame_dispatch_call a /\
exists u,evaluate(frame_dispatch_call,a)=(None,u) /\y=leave_dispatch(dec_clock x)u pc) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
End Qz2eae.

Module Qz2eaf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz98a Qz469 Qz505 Qz1dad Qz1cdb Qz1f05 Qz1da3 Qz1dbc Qzd Qz257 Qz2e79 Qz248 Qz1ab4 Qz1708 Qz45e Qz200 Qz5d6 Qz5d4 Qz993 Qz169f Qz858 Qz1e Qz2ef Qz7ca Qz7cd Qz464 Qz1257 Qz1dd Qz7d9 Qz1d0 Qza14 Qza1 Qz11b1 Qz1e3 Qzf Qz1029 Qz15 Qzaf Qz9b Qz1e31 Qz1f04 Qzd25.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Local Definition leaf_site:=is_call_to(strlit "ws_account_leaf").
Local Example leaf_excluded:
forallb(excluded_entry leaf_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry leaf_site init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example nibble_same:
forallb(Qz257.entry_ok nibble_buffer gs_allow)(functions guestAst)=true /\
Qz257.keeps_key nibble_buffer gs_allow witness_optional=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem dispatch_account_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys witness_optional s ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(witness_optional,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Arena:guest_arenas s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(paired_source_arena leaf_site start s witness_optional lower(proj1 leaf_excluded)(proj2 leaf_excluded)
eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp & fp & top & (H & _) & _ & L & _).
destruct(dispatch_nibble_order input ctxt s0 k sys witness_optional s D Sys Path)as(bs & nib & G & N & Below).
assert(Nib:forall p u,reached witness_optional s p u ->FLOOKUP(globals u)nibble_buffer=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_same)_ _ _ _ C (proj2 nibble_same)A));exact N. }
assert(Fl:pointer_property(above_floor 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n sponge_frontier<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n heap_limit<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n heap_limit).
{ rewrite(dispatch_block_same sys s _ (path_code _ _ (proj1 M) _ _ Sys) Path),Base in G;injection G as <-;exact BsBound. }
refine(witness_high_cell_frame s t a nib _ 0 C ltac:(lia) ltac:(lia) Top Nib Fl
(witness_layout_direct start s M B Root) _ Run Logic.I).
refine(witness_decoder_high start s a sp M B (installed_root_constants input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(reached_exit_clock _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(paired_source_arena decode_site start u decode_call lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem dispatch_storage_root_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_ws_storage_root_of)s ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(function_body guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Path))as C.
cbn[function_body guestFn_ws_storage_root_of body]in Run.
destruct(lexical_binding_return _ s s t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z & last & En & Body & L & Post & ->).
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(witness_optional,One)))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys witness_optional(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_ =>
pose proof(read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity)
y last _ (lreach_code _ _ _ _ C L) Post)as Data;
change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)
end.
exact(dispatch_account_high input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.

Theorem dispatch_reads_from_trie input ctxt s0 k sys x t sp lower v base floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start main sys ->reached main sys world_body x ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals x) ->lower<=clock t ->
evaluate(world_body,x)=(Some(panSem.Return v),t) ->
scratchStart<=floor ->w2n sp<=floor ->
storage_trie_frames x sp lower floor ->world_state_reads x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mx.
pose proof(storage_cursor_at x y world_body sp site Mx Ptr (proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ At)(Qz1257.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(reached_return_time _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K (N.le_trans _ _ _ Time T) Body)].
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (lreach_code _ _ _ _ (proj1 Mx)At) En Fn)as ->.
intros a A;exact(dispatch_storage_root_high input ctxt s0 k sys _ z sp lower val base D M B Sys
(reached_trans _ _ _ _ _ _ Path Call) U P Base Limit K (N.le_trans _ _ _ Time T) Body a
(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End Qz2eaf.

Module Qz2eb0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1db4 Qz1cdd Qz1da3 Qz1dba Qzd Qz2e79 Qz13eb Qz1db9 Qz200 Qz169f Qz1e Qz1257 Qz1dd Qz1d0 Qz1e3 Qzf Qz1029 Qz15 Qzc6 Qz9b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Lemma dispatch_trie_frame input ctxt s0 k sys s t bs args b ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys world_body s ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
forall site x,lreach world_body s site x ->
Qz1d0.entry_call x(strlit "trie_lookup")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->
unchanged_above x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _ L))as Site.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Site))as C.
destruct(dispatch_nibble_order input ctxt s0 k sys site x D Sys Site)as(bs' & nib & B & N & Bound).
rewrite(dispatch_block_same sys x _ (path_code _ _ (proj1 M) _ _ Sys) Site),G in B;injection B as <-.
assert(Fn:FLOOKUP guest_table(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(function_body guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(trie_lookup_frame (set_locals ls(dec_clock x))t v nib C N ltac:(lia) Run)as(_ & Keep).
intros a A;change scratchStart with (w2n heap_limit)in A;exact(Keep a ltac:(lia)).
Qed.

Theorem dispatch_read_frames input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->reached Qz15.entry_call start main sys ->reached main sys (function_body guestFn_op_sload)h ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
world_sites h rec ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run (Ms & _) Bank.
destruct(proj1(proj2(proj1 Bank)))as(base & cap & top & _ & _ & Ptr & Bound & _).
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Ms) En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qz1257.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(world_read_at (set_locals ls(dec_clock s))top (w2n rec) Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(reached_trans _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena & Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call (or_introl Root) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_introl Trie)) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_intror Hash)) Entry Body).
- intros a A;exact(dispatch_trie_frame input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
(reached_trans _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a
(N.le_trans _ _ _ (executing_stack_floor s ev rec(proj1 Bank))A)).
Qed.
End Qz2eb0.

Module Qz2eb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1db4 Qzd Qz257 Qz2e78 Qz13e3 Qz200 Qz136 Qzfc5 Qz26 Qz9af Qz1bc3 Qz1bc4 Qz1f41 Qz2e93 Qzf33 Qz1e Qz2ef Qz9fa Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz2e8a Qz15 Qza01 Qz84f.
Import Qz1f44 Qz2e91 Qz2e8d Qz1ced Qz13eb Qz12c Qz483.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Definition storage_read_frames(s:S)(ev rec:word 64):=forall h,
reached frame_dispatch_call s(function_body guestFn_op_sload)h ->state_frame h=state_frame s ->
forall bs pl rows n bo arr tx log builder msg fence first a b,
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev.

Theorem storage_load_target input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
storage_read_frames s ev rec ->qbb s ev rec t /\gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros D start Site Fetch Run St Buf Fr Gap L Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Handler:forall h z r,reached frame_dispatch_call s(function_body guestFn_op_sload)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sload,h)=(r,z) ->finish_or_error r ->
qbb s ev rec z /\gas_cell z ev 112=gas_cell s ev 112).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
assert(All:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u A;pose proof(reached_trans _ _ _ _ _ _ At A)as R.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Key. }
pose proof(sload_light h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh
(proj1(proj1(proj1(proj1 Live)))) Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia) Space All Order
(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live)) Body Flow)as(((Stack & Obs) & Bz) & Slot).
split;[|unfold gas_cell;rewrite <-(f_equal memory E:memory h=memory s);exact Slot].
refine(conj(conj Stack _)Bz).
intros addr W;rewrite(Obs addr W);exact(proj2(proj1 Live)addr W).
}
split.
- refine(simple_dispatch_handler s t ev rec 84 ltac:(cbn;tauto) Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(target_slot s ev rec Fr Gap St)as(_ & Hand & _).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack & Obs) & Bz) & Slot).
destruct(target_slot z ev rec Fr Gap Stack)as(_ & _ & Cells).
unfold gas_cell in Slot;now rewrite <-Slot.
Qed.
End Qz2eb1.

Module Qz2eb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1f06 Qz1dbb Qz1dbc Qzd Qz2e79 Qz2eaf Qz2eb0 Qz45f Qz13eb Qz13e3 Qz200 Qz26 Qz2eb1 Qz1e Qz7ca Qz1dd Qz1d0 Qza14 Qz1e3 Qzf Qz15.
Import Qza0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition dispatch_cache lower (s:S)(ev rec:word 64):=forall h,
reached frame_dispatch_call s(function_body guestFn_op_sload)h ->state_frame h=state_frame s ->cache_at_sload h lower.

Theorem dispatch_cache_frames input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call s ->evaluate(frame_dispatch_call,s)=(None,t) ->
lower<=clock t ->executing_stack_state s ev rec ->dispatch_cache lower s ev rec ->storage_read_frames s ev rec.
Proof.
intros D start U P Sys Run Time Live Cache h Body E bs pl rows n bo arr tx log builder msg fence first a b L.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs0 & Ts & _).
rewrite(dispatch_block_same s h _ (path_code _ _ (proj1 M) _ _ Sys) Body)in Bs0.
assert(EndTime:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P (Cache h Body E))as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ EndTime (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec Live)(dispatch_reads_from_trie input ctxt s0 k s x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec Live) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(dispatch_read_frames input ctxt s0 k s _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
exact Frames.
Qed.
End Qz2eb2.

Module Qz2eb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1db4 Qzd Qz257 Qz2e78 Qz13e3 Qz200 Qz136 Qzfc5 Qz26 Qz9af Qz1bc3 Qz1bc4 Qz1f41 Qz2e93 Qzf33 Qz1e Qz2ef Qz9fa Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz2e8a Qz15 Qza01 Qz84f.
Import Qz2e84 Qz2eb2 Qz2e79 Qz1f09 Qz20e8 Qz7ca Qz1dd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition load_cache_head(start s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first a b,
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b /\
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first.

Theorem dispatch_cache_of_head input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call s ->evaluate(frame_dispatch_call,s)=(None,t) ->
lower<=clock t ->executing_stack_state s ev rec ->frame_record ev ->
load_cache_head start s ev rec ->dispatch_cache lower s ev rec.
Proof.
intros D start U P Site Run Time St Fr (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & L & Head) h At E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site At)as(block & B & Sk).
rewrite(dispatch_block_same s h _ (proj1 Ms) At),Bs in B;injection B as <-.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(TimeS:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
refine(dispatch_cache_from_mark input ctxt s0 k s h lower D M Site At TimeS U P _).
refine(sload_world_from_get start h bs pl rows n bo arr tx log builder msg fence first Mh Order _).
refine(get_from_cache_head start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Mh Rh _ Fr _
ltac:(change sourceBase with 2701131776 in Lo;lia) Space Sk Order _).
- rewrite G;exact(proj1(proj1 St)).
- rewrite G;exact Key.
- rewrite E;exact Head.
Qed.
End Qz2eb3.

Module Qz2eb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1db4 Qz1daf Qz1da1 Qz1cdc Qz1da2 Qz1cdd Qz1db0 Qzd Qz258 Qz2e89 Qz13eb Qz170d Qz1727 Qz136 Qz1ccc Qz1f45 Qz169f Qz483 Qz1033 Qz1f41 Qzf33 Qz1e Qze13 Qz959 Qz3bb Qz95a Qz1d0 Qzf Qz1029 Qza01 Qz84f Qz9b.
Import Qz2ef Qz1f44 Qz96 Qz12c Qz505 Qzeec Qz1f2d Qz785 Qz1248 Qz2266 Qz1b2b Qz2e8d Qza1 Qzfc5 Qz487 Qza0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Import Qz30f Qz1418 Qz2e93 Qz2e7a Qz2e82 Qz2e8e.
Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Definition recipient_read_sites {F}(h:state 64 F)(rec:word 64) bs pl rows n bo arr tx log builder msg fence first ev:=
forall site x args b ls rt z v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz1d0.entry_call x(strlit "get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
sinv bs pl rows n bo arr tx log builder msg fence first ev x ->
bank_words h x ev rec ->
world_read_recipient(set_locals ls(dec_clock x))msg.

Theorem sload_recipient {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
recipient_read_sites h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
qbb h ev rec t /\gas_cell t msg 32=gas_cell h msg 32.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames World Live Run Good.
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Low:w2n(msg+n2w 32)%w+8<=scratchStart)by lia.
set(Q:=fun y:state 64 F=>qbb h ev rec y /\gas_cell y msg 32=gas_cell h msg 32).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y _ Eq _ _ (B & Ptr);split;[exact(qbb_data h x y ev rec Eq B)|unfold gas_cell;rewrite(f_equal (@fst _ _) Eq:memory y=memory x);exact Ptr]).
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move load_allowed _ M load_allowed_ok r t (conj Live eq_refl) Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold load_allowed in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply lexical_invocation_from_reached;intros x b ls rt o z At (W & Ptr) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(below_slot x ev rec _ Fr Gap (proj1(proj1 W)) Low)as(Clear & _ & Sx).
exact(eq_trans(proj2(proj2(packet_stack_writer _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W). }
unfold load_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (W & Keep) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
split;[|rewrite <-Keep;apply Words;right;lia].
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At (W & Keep) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1(proj1 W)))as Floor.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
split;[|rewrite <-Keep;apply Words;right;destruct Order;lia].
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ Floor A)))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
split.
2:{ exact(eq_trans(storage_warm_root (set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v
Mx Fr E K Links Order R' Body)Keep). }
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W)).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- intros addr A;exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body addr (N.le_trans _ _ _ Floor A)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(World site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as Wsite.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
split.
2:{ exact(eq_trans(storage_read_recipient (set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first v
Mx R' K Order Wsite Body)Keep). }
refine(high_keys_banks h x z ev rec Fr Gap _ _ (proj1 W)(proj2 W)).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W)))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W))) H) Body).
Qed.
End Qz2eb4.

Module Qz2eb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1ae5 Qz12c Qzd Qz257 Qz2e78 Qz13eb Qz13e3 Qz45e Qz200 Qz136 Qzd9f Qzfc5 Qz26 Qz9af Qz1bc3 Qz1bc4 Qz1f41 Qz1f44 Qz2eb1 Qzf33 Qz1e Qz2ef Qz9fa Qz1d0 Qza0 Qza1 Qz2e8e Qz2eb4 Qz2e91 Qz1e3 Qzf Qz15 Qza01 Qz84f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sload_dispatch_recipient input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n bs ->
storage_read_frames s ev rec ->(forall h,reached frame_dispatch_call s(function_body guestFn_op_sload)h ->state_frame h=state_frame s ->
recipient_read_sites h rec bs pl rows n bo arr tx log builder msg fence first ev) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap (e & rr & a & b & _ & _ & _ & (E0 & _) & L) Sponge Frames World.
pose proof St as((A0 & _) & _).
unfold active_child in E0,A0;rewrite A0 in E0;injection E0 as <-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(receipt_root_low s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(below_slot s ev rec _ Fr Gap St Below)as(_ & Hand & _).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
assert(All:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u A;pose proof(reached_trans _ _ _ _ _ _ At A)as R.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Key. }
pose proof(sload_recipient h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh
(proj1(proj1(proj1(proj1 Live)))) Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia) Space All Order
(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh) (World h At E)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live)) Body Flow)as(((Stack & Obs) & Bz) & Slot).
refine(below_cell z ev rec _ _ Below Stack _).
unfold gas_cell in Slot;rewrite(f_equal memory E:memory h=memory s)in Slot.
exact Slot.
Qed.
End Qz2eb5.

Module Qz2eb6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cde Qz1cdf Qz1dae Qz1daf Qz2122 Qz1cdd Qzd Qz2e78 Qz2e79 Qz2eb3 Qz13e3 Qz200 Qz136 Qz26 Qz1bc3 Qz1bc4 Qz169f Qzf33 Qz1e Qz2ef Qz7ca Qz13ec Qz30f Qz1d0 Qza0 Qza1 Qz2eb4 Qz2e86 Qz1e3 Qzd81 Qzf Qza12 Qz1029 Qz15 Qz1a0 Qzc46.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Definition recipient_cache_gap {F}(s:state 64 F)msg:=
forall hp ws item,witness_storage_cache s hp ws item ->
w2n ws<=w2n msg /\apart_from(recipient_region msg)item.

Theorem dispatch_recipient_sites input ctxt s0 k lower sys ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
executing_stack_state sys ev rec ->frame_record ev ->load_cache_head start sys ev rec ->
recipient_cache_gap (state_frame sys) msg ->
forall h,reached frame_dispatch_call sys(function_body guestFn_op_sload)h ->state_frame h=state_frame sys ->
forall bs pl rows n bo arr tx log builder fence first,
runtime_message_tables h bs pl rows n bo arr tx log builder msg fence first ->
recipient_read_sites h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start Site U P Cut St Fr (bs & pl & rows & n & bo & arr & tx & log & builder & other & fence & first & a & b & L & Head)
Gap h At E b1 p1 r1 n1 o1 a1 t1 l1 g1 f1 i1 R1 site x args bd ls rt z v Lex Call En Run _ _.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k sys D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(linked_driver_same_data sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
destruct(initialized_dispatch_storage_key input ctxt s0 k sys _ _ D Site At)as(block & B & Sk).
rewrite(dispatch_block_same sys h _ (proj1 Ms) At),Bs in B;injection B as <-.
assert(G:globals h=globals sys)by exact(f_equal (@globals _ _) E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(lreach_code _ _ _ _ (proj1 Mh) Lex)as C.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(function_body guestFn_op_sload)h read_storage_body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
refine(dispatch_world_recipient input ctxt s0 k lower sys _ msg D Site (reached_trans _ _ _ _ _ _ At Enter) U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(lreach_reached _ _ _ _ Inside))as ToY.
destruct R1 as(h0 & _ & _ & _ & Ptr & _ & Bound & _ & _ & _ & Size0 & First0 & _).
destruct(sload_witness_floor h y h0 (proj1 Mh) Ptr Bound ToY)as(top & Htop & Grow & Max).
destruct(Head kb Key)as(ws & item & Work & _ & Prefix).
destruct(proj1 Prefix)as(oldhp & _ & _ & _ & _ & Ready0).
destruct(Gap oldhp ws item Ready0)as(Low & Sep).
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite <-E in Prefix.
pose proof(cache_prefix_frame (state_frame h) h ws item kb bs pl rows n bo arr tx log builder other fence first Prefix ltac:(lia) Space Order eq_refl eq_refl eq_refl (fun _ _ _ _=>eq_refl))as Input.
pose proof(linked_cold h bs pl rows n bo arr tx log builder other fence first ev kb a b Rh ltac:(lia) Space)as Ready.
destruct(Qz1dae.sload_calls_cached h bs pl rows n bo arr tx log builder other fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia) Space Sk Order Ready x site (strlit "get_storage") args Lex Call (or_intror eq_refl))as((_ & _ & (_ & Skx) & _) & Out).
pose proof(proj1(proj2 Input))as Apart.
pose proof(cached_key_frame x (set_locals ls(dec_clock x)) ws item bs pl rows n bo arr tx log builder other fence first
(Out eq_refl ws item Input) Apart Order eq_refl eq_refl eq_refl (fun _ _=>eq_refl))as Layout.
destruct(cache_at_world_call (set_locals ls(dec_clock x)) y ws item bs pl rows n bo arr tx log builder other fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter) Apart Layout Skx Order Inside (conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Cache).
unfold heap_ptr_at in Htop,Heap;rewrite Htop in Heap;injection Heap as <-.
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj Low(conj _ Sep))))));lia.
Qed.

Import Qz12c Qzd9f Qz45e Qz2eb2 Qz2eb5 Qzfc5 Qz1ae5.
Theorem sload_cache_recipient input ctxt s0 k lower (s t:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock t ->load_cache_head start s ev rec ->recipient_cache_gap (state_frame s)msg ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap Warm Sponge U P Time Head Apart.
pose proof(dispatch_cache_of_head input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
refine(sload_dispatch_recipient input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first
D Site Fetch Run St Buf Fr Gap Warm Sponge
(dispatch_cache_frames input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache) _).
intros h At E.
refine(dispatch_recipient_sites input ctxt s0 k lower s ev rec msg D Site U P _ St Fr Head Apart
h At E bs pl rows n bo arr tx log builder fence first _).
- rewrite Run;exact Time.
- destruct Warm as(e & r & aa & ak & _ & _ & _ & _ & L).
exact(proj1(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)).
Qed.
End Qz2eb6.

Module Qz2eb7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz24a0 Qz29c2 Qz1dae Qz1daf Qz1db0 Qzd Qzf2b Qz170d Qz1727 Qz136 Qz169f Qz483 Qz1033 Qz1f41 Qz2e93 Qzf33 Qz1e Qze13 Qzd5 Qz959 Qz2ef Qz95a Qz30f Qz1d0 Qz2e99 Qzd81 Qzf Qz1029 Qza01 Qz84f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem packet_load_writer {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:
let Pass:=fun s t=>packet_reservations s t bs tx msg fence first sel in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
load_writers f=true ->lreach(function_body guestFn_op_sload)h site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
qbb h ev rec x ->Pass h x ->
(f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(RM:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first)
by exact(proj1(P _ (proj1 Links))).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof Order as(Lo & Hi).
pose proof(All _ _ (lreach_reached _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) ->Pass x z).
{ intros G W;refine(packet_reservations_low x z _ _ _ _ _ _ (buffer_reservations x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _) _).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold load_writers in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia) At Here En Body Flow)as(G & W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:evm_quiet_fn f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Other as[->|[->| ->]].
+ pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C Sx
ltac:(pose proof(w2n_lt tx);lia) Body)as(G & _ & _ & _ & W & _).
exact(Buf G(or_intror W)).
+ pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB (All _ _ (reached_root _ _)) Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
refine(packet_reservations_trans x c z bs tx msg fence first _ (packet_reservations_frame x c _ _ _ _ _ _ eq_refl) _).
pose proof(packet_warm_storage c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v
ltac:(lia) Mx Fr (proj1(proj1(proj1(proj1 Bank)))) Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order (rt_same x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl) Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post & Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+ exact(Get eq_refl v eq_refl).
Qed.
End Qz2eb7.

Module Qz2eb8.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10e9 Qz12f3 Qzc93 Qzd Qz10e2 Qz1708 Qz12f2 Qz169d Qz30f Qza0 Qzf Qz1029.
Import Qz1f2e Qz311 Qz13fe Qz1d0 Qz1e Qza1 Qz136 Qzf0e Qz483 Qz487 Qz9b Qz13fd.
Import Parameters.
Import Qz1e3 Qzeec.
Import Qz2ef.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate guest_table guestAst.


Lemma load_exit_words {F}(h t x z:state 64 F) ev rec site args body ls rt r v:
mapped h ->frame_record ev ->startup_stack z ev rec ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz1d0.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall p,w2n p+8<=scratchStart ->memory t p=memory z p.
Proof.
intros M Fr St Run Good At Here En Body.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(mapped_preserved _ _ _ _ Body Mx)as Mz.
destruct(first_mark_run storage_binding (strlit "get_storage") (function_body guestFn_op_sload)
storage_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold storage_phrase in Rest.
apply lreach_deccall_inv in Rest;destruct Rest as[[-> ->]|(p & l & ty & w & u & _ & _ & _ & _ & Later)].
2:{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(storage_phrase,mid))as[out last]eqn:Exit.
destruct(caller_path_exit_memory _ _ _ _ _ Prefix out last Exit)as(end_ & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
cbn[calls_here]in Here;destruct Here as(_ & Ha);subst args.
destruct En as(vs & Args & Look & Left).
unfold storage_phrase in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_ && _)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in *;set(entry:=s)in * end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as <- <-.
destruct(stack_phrase_catalog_footprint tail entry y ev rec 5 result
ltac:(vm_compute;reflexivity) Mz Fr St Post ltac:(destruct result;[exact Good|contradiction]))as(_ & _ & Words).
intros p Hi;rewrite(f_equal fst Same:memory t=memory y);exact(Words p Hi).
- injection Exit as <- <-;destruct Good.
Qed.
End Qz2eb8.

Module Qz2eb9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz29c2 Qz1db4 Qzd Qz136 Qz483 Qz1f41 Qz1f44 Qz2e93 Qzf33 Qz1e Qze13 Qz1ac2 Qz30f Qz1d0 Qz2eb7 Qz1a68 Qzf Qz1029 Qz13fe Qza01 Qz84f Qz1a0.
Import Qz2eb8 Qz1f45 Qz959 Qz95a Qz1b21 Qz819 Qza1 Qzf20 Qz2ef.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition load_words {F}(x z:state 64 F)bs tx msg fence first (sel:word 64->N->Prop):=
forall X,runtime_tables_owning x bs tx msg fence first X ->
forall b len addr,X b len ->sel b len ->w2n msg+176<=w2n b ->contained_word b len addr ->
memory z addr=memory x addr.

Theorem packet_load_body {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:
let Pass:=fun s t=>packet_reservations s t bs tx msg fence first sel in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz1d0.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->Pass h x ->load_words x z bs tx msg fence first sel) ->
qbb h ev rec h ->evaluate(function_body guestFn_op_sload,h)=(o,t) ->finish_or_error o ->
load_words h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
(* Once get_storage returns, the suffix is stack-only. The second
    disjunct therefore records the final result without re-establishing
    a table invariant at the end of the storage lookup. *)
set(Done:=load_words h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:I t).
2:{ destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(proj2(sload_observe I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ (or_introl(packet_reservations_frame h h _ _ _ _ _ _ eq_refl)) Q Run Good)).
- intros x z E D B [Prior|Result];[left|now right].
refine(packet_reservations_trans h x z _ _ _ _ _ _ Prior (packet_reservations_low x z _ _ _ _ _ _ _ _)).
+ intros owns R;refine(runtime_tables_heap_frame x z _ _ _ _ _ owns R D B _ _).
* intros k _;now rewrite(f_equal snd E:globals z=globals x).
* intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+ intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At (Bank & Prior) En Body Flow.
split;[exact(stack_inv_q _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj (proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(packet_reservations_trans h x z _ _ _ _ _ _ Prior (packet_reservations_low x z _ _ _ _ _ _ _ (fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp & _ & _ & _ & Hp & A & Lim & _).
refine(owning_heap_frame x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z (site & f & args & body & ls & rt & r & Writer & At & Here & En & Body & Flow) Bank [Prior|Result] Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
pose proof(high_keys_banks h x z ev rec Fr Gap Keys Words (proj1 Bank)(proj2 Bank))as Bz.
pose proof(load_exit_words h t x z ev rec site args body ls rt o v M Fr (proj1(proj1(proj1 Bz))) Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx & Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold contained_word in Cell;lia. }
left;refine(packet_reservations_trans h x z _ _ _ _ _ _ Prior
(packet_load_writer sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End Qz2eb9.

Module Qz2eba.
Import Qz48f.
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
Import Qz12c Qzd Qzb Qz2e8 Qz13e3 Qz200 Qz96 Qz136 Qz483 Qz1c07 Qz1e Qzfa Qzeb Qz1d0 Qza0 Qza1 Qz1930 Qzf Qz1ced Qz6f Qzee5.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Theorem routed_place_dispatch {F}(s t:state 64 F) ev rec l op name body:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP guest_table name=Some([], (body,One)) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached frame_dispatch_call s(body)h ->
state_frame h=state_frame s ->evaluate(body,h)=(o,y) ->
finish_or_error o ->placeP y ev rec l) ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Route Fn Fetch M Fr Gap WW Call.
pose proof(reached_dispatch_entry _ s s t(n2w op)(proj1 M)(reached_root frame_dispatch_call s) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }

assert(Action:forall z r,evaluate(dispatcher,dispatch_entry s(n2w op))=(r,z) ->finish_or_error r ->
placeP z ev rec l).
{ intros z r Run Fl.
assert(Done:forall h t' o,reached frame_dispatch_call s(body)h ->
state_frame h=state_frame s ->evaluate(body,h)=(o,t') ->
state_frame z=state_frame t' ->Qz483.finish_or_error o ->placeP z ev rec l).
{ intros h t' o At En Exec End Flow.
exact(placeP_data t' z ev rec l (f_equal (@memory_globals _) End) (WW h t' o At En Exec Flow)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(handler_return_gen _ s (dispatch_entry s(n2w op)) z op _ _ rv Route Fn (proj1 M)Hop DL Run)
as(h & t' & value & At & En & Exec & End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(handler_exception_gen _ s (dispatch_entry s(n2w op)) z op _ _ exn Route Fn (proj1 M)Hop DL Run)
as(h & t' & At & En & Exec & End).
exact(Done h t' _ At En Exec End eq_refl).
}
set(en:=dispatch_entry s(n2w op)).
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t (n2w op) kk(proj1 M)Fetch Call W)as(z & j & Cost & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Theorem simple_place_dispatch {F}(s t:state 64 F) ev rec l op:
List.In op simple_ops ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached frame_dispatch_call s(function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(o,y) ->
finish_or_error o ->placeP y ev rec l) ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Byte.
exact(routed_place_dispatch s t ev rec l op (simple_name op) (function_body(simple_decl op))
(simple_route op Byte)(simple_fn op Byte)).
Qed.
End Qz2eba.

Module Qz2ebb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz21dd Qz29c2 Qz2257 Qz2b49 Qz2267 Qz2b66 Qzd Qz257 Qz2e78 Qz2eb3 Qz2eb2 Qz13e7 Qz13eb Qz1b30 Qz200 Qz136 Qzfc5 Qz26 Qz9af Qz1bc3 Qz1bc4 Qz483 Qz1c07 Qz1f41 Qz1f44 Qz2eb1 Qz2e93 Qzf33 Qz1e Qz95b Qz13b8 Qz1b17 Qz2ef Qz7ca Qz9fa Qz30f Qz1d0 Qza0 Qza1 Qz2eb9 Qz2e8e Qz2eba Qz2e91 Qz1ba7 Qz1b21 Qz1e3 Qzf Qz819 Qz1029 Qz15 Qz1b2b Qza01 Qz84f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Definition load_packet_reads (s:S) lower bs tx msg fence first ev rec tail:=
let sel:=fun b len=>exists p r,List.In(p,r)((ev,rec)::tail) /\relocated_segment s p b len in
let Pass:=fun x y=>packet_reservations x y bs tx msg fence first sel in
forall g,reached frame_dispatch_call s(function_body guestFn_op_sload)g ->state_frame g=state_frame s ->
forall x z site args body ls rt v,
lreach(function_body guestFn_op_sload)g site x ->calls_here site(strlit "get_storage")args ->
Qz1d0.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lower<=clock z ->qbb g ev rec x ->Pass g x ->load_words x z bs tx msg fence first sel.

Theorem packet_sload input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l s ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock t ->load_cache_head start s ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->preserves_regions s t bs tx msg fence first ->
load_packet_reads s lower bs tx msg fence first ev rec tail ->
xinv ev rec tail l t /\observed_equal s t ev rec /\
(forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Head Nest Buf C Move Get.
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(dispatch_cache_of_head input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(dispatch_cache_frames input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached frame_dispatch_call s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u R.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }

assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
destruct(storage_load_target input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Fetch Run St Buf Fr Gap L Frames)as(((_ & Obs) & _) & _).
set(sel:=fun base len=>exists p r,List.In(p,r)((ev,rec)::tail) /\relocated_segment s p base len).
set(I:=fun x:S=>placeP x ev rec l /\
forall p,kept_class ev rec p ->w2n rec<=w2n p ->cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p)).
assert(Handler:forall g y r,reached frame_dispatch_call s(function_body guestFn_op_sload)g ->
state_frame g=state_frame s ->evaluate(function_body guestFn_op_sload,g)=(r,y) ->finish_or_error r ->load_words g y bs tx msg fence first sel /\I y).
{ intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(linked_driver_same_data s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(qbb_frame s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg & _) & Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))
by(rewrite(f_equal (@globals _ _) E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(function_body guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
split.
{ refine(packet_load_body sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg (proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg) _ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(function_body guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit Enter) Run Body)). }
refine(proj2(sload_frame I g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg (proj1(proj1(proj1(proj1 Q)))) Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg) _ _ _ _ Q Act Flow)).
- intros x z Eq (B & W);split;[exact(placeP_data x z ev rec l Eq B)|].
intros p Cl Hi Cell;exact(cellP_data x z ev rec p _ Eq(W p Cl Hi Cell)).
- intros site f args Stack Here x body ls rt o z At (Banks & B & W) En Body Good.
split;[exact(stack_inv_q _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Banks En Body Good)|].
split;[exact(placement_stack_writer _ g ev rec l Mg Fr Gap site f args Stack Here x body ls rt o z At B En Body Good)|].
intros p Cl Hi Cell;exact(packet_stack_writer _ g ev rec p _ Mg Fr Gap Cl site f args Stack Here
x body ls rt o z At (W p Cl Hi Cell) En Body Good).
- intros x z Banks (B & W) Keys Words.
split;[exact(proj1(sload_place_record x z ev rec l Fr Gap (conj B(proj2 Banks)) Keys Words))|].
intros p Cl Hi Cell;exact(read_cell_high x z ev rec p _ Fr Gap Hi (W p Cl Hi Cell) Keys Words).
- split;[exact(placeP_data s g ev rec l (f_equal (@memory_globals _) E)(conj St Place))|].
intros p _ _ Cell;exact(cellP_data s g ev rec p _ (f_equal (@memory_globals _) E) Cell). }
pose proof(simple_place_dispatch s t ev rec l 84 ltac:(cbn;tauto) Fetch Ms Fr Gap
(fun g y r Hit E Act Flow=>proj1(proj2(Handler g y r Hit E Act Flow))) Run)as Post.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(Keep:forall p,owned_packet_cell s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap Low Hand _ Run).

intros g y r Hit E Act Flow;exact(proj2(proj2(Handler g y r Hit E Act Flow))addr Clear Above Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,relocated_segment s p base len ->
forall addr,contained_word base len addr ->memory t addr=memory s addr).
{ intros p rr Member base len Seg addr Cell.
destruct C as(owns & Rt & All).
destruct(All p rr Member base len Seg)as(Own & Floor).
assert(Below:w2n addr+8<=scratchStart).
{ destruct Rt as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold contained_word in Cell;lia. }
destruct(below_slot s ev rec addr Fr Gap St Below)as(_ & Hand & _).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap Low Hand _ Run).
intros g y r Hit E Act Flow.
destruct(Handler g y r Hit E Act Flow)as(Pass & (Sy & _) & _).
refine(below_cell y ev rec addr _ Below Sy _).
destruct(packet_reservations_frame s g bs tx msg fence first sel E owns Rt)as(Rg & Frame).
rewrite(Pass owns Rg base len addr Own (ex_intro _ p(ex_intro _ rr(conj Member Seg))) Floor Cell).
exact(Frame base len addr Own (ex_intro _ p(ex_intro _ rr(conj Member Seg))) Floor Cell). }
pose proof(protected_chain_dispatch s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End Qz2ebb.

Module Qz2ebc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cde Qz1cdf Qz1a70 Qz1dae Qz20e8 Qz1daf Qz2122 Qz1cdd Qzd Qz2e78 Qz2e79 Qz13e3 Qz170d Qz200 Qz136 Qz26 Qz1bc3 Qz1bc4 Qz169f Qzf33 Qz1e Qz2ef Qz7ca Qz13ec Qz30f Qz1d0 Qza0 Qza1 Qz2eb6 Qz2eb9 Qz2ebb Qz2e82 Qz2e86 Qz1ba7 Qz1b21 Qz1e3 Qzf Qza12 Qz1029 Qz15 Qz1a0 Qzc46.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Definition load_packet_gap {F}(s:state 64 F)(frames:list(word 64*word 64)) :=
forall hp ws item,witness_storage_cache (state_frame s) hp ws item ->
apart_from (fun base len=>exists p r,List.In(p,r)frames /\relocated_segment s p base len)item.

Theorem dispatch_packet_reads input ctxt s0 k lower sys ev rec tail bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
executing_stack_state sys ev rec ->frame_record ev ->
linked_driver_memory sys bs pl rows n bo arr tx log builder msg fence first ev a b ->
sload_head_cache start (state_frame sys) bs pl rows n bo arr tx log builder msg fence first ->
recipient_cache_gap (state_frame sys)msg ->
reserved_chain sys bs tx msg fence first ((ev,rec)::tail) ->load_packet_gap sys ((ev,rec)::tail) ->
load_packet_reads sys lower bs tx msg fence first ev rec tail.
Proof.
intros D start Site U P Cut St Fr L Head Gap (owns & R0 & All) Disjoint. unfold load_packet_reads. intros h At E
x z site args bd ls rt v Lex Call En Run _ _ _. unfold load_words. intros X RX base len watch Own Pick High Cell.
pose proof Pick as(p & r & Member & Seg).
destruct(All p r Member base len Seg)as(Old & _).
pose proof R0 as(h0 & _ & _ & _ & Ptr & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Old)as(_ & SizeB & TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k sys D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(linked_driver_same_data sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
destruct(initialized_dispatch_storage_key input ctxt s0 k sys _ _ D Site At)as(block & B & Sk).
rewrite(dispatch_block_same sys h _ (proj1 Ms) At),Bs in B;injection B as <-.
assert(G:globals h=globals sys)by exact(f_equal (@globals _ _) E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(lreach_code _ _ _ _ (proj1 Mh) Lex)as C.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(function_body guestFn_op_sload)h read_storage_body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }

destruct(Head kb Key)as(ws & item & Work & _ & Prefix).
destruct(proj1 Prefix)as(oldhp & _ & _ & _ & _ & Ready0).
destruct(Gap oldhp ws item Ready0)as(Low & _).
pose proof(Disjoint oldhp ws item Ready0)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite <-E in Prefix.
pose proof(cache_prefix_frame (state_frame h) h ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix ltac:(lia) Space Order eq_refl eq_refl eq_refl (fun _ _ _ _=>eq_refl))as Input.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia) Space)as Ready.
destruct(Qz1dae.sload_calls_cached h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia) Space Sk Order Ready x site (strlit "get_storage") args Lex Call (or_intror eq_refl))as((Mx & Rx & (_ & Skx) & _) & Out).

pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
refine(storage_read_packet_word (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first watch v
Mx Rx' Skx Order ltac:(lia) _ _ Run).
- exists X,base,len;exact(conj (preserve_reservations_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ eq_refl X RX)
(conj Own(conj High Cell))).
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site (reached_trans _ _ _ _ _ _ At Enter) U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(lreach_reached _ _ _ _ Inside))as ToY.
assert(Ph:heap_ptr_at h h0)by(unfold heap_ptr_at;rewrite G;exact Ptr).
destruct(sload_witness_floor h y h0 (proj1 Mh) Ph Bound ToY)as(top & Htop & Grow & Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(cached_key_frame x (set_locals ls(dec_clock x)) ws item bs pl rows n bo arr tx log builder msg fence first
(Out eq_refl ws item Input) Apart Order eq_refl eq_refl eq_refl (fun _ _=>eq_refl))as Layout.
destruct(cache_at_world_call (set_locals ls(dec_clock x)) y ws item bs pl rows n bo arr tx log builder msg fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter) Apart Layout Skx Order Inside (conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Cache).
unfold heap_ptr_at in Htop,Heap;rewrite Htop in Heap;injection Heap as <-.

split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _ (conj _ _))))));try lia.
intros u m c l (-> & ->) Hit;exact(Sep base len c l Pick Hit).
Qed.

Import Qz207 Qzd9f Qzf58 Qz70 Qz36a Qz2e75.
Definition load_packet_site {F}(start head:state 64 F) lower bs pl rows n bo arr tx log builder msg fence first (Live:state 64 F->Prop):=
forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->Live x ->
forall a u,state_frame a=state_frame x ->
reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
forall ev rec tail,current_chain x ev rec tail ->reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
receipt_cache_owner a bs pl rows n bo arr tx log builder msg fence first /\load_packet_gap a ((ev,rec)::tail).
End Qz2ebc.

Module Qz2ebd.
Import Qz1abf Qz1abb Qz2e7f Qzf20 Qza12 Qz819.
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
Import Qz1cd0 Qz228a Qz22cc Qz22ad Qz22bc Qz12c Qz45e Qz1a9c Qz136 Qz1eda Qzd6c Qz1e Qz95b Qz1d0 Qz1170 Qza0 Qz2e9b Qzd81 Qzf Qz1029 Qz9b Qzd Qzb Qz30f.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* The table membership and the watched interval are needed only at
   entry. The account read preserves the same storage directory rows. *)
Definition setter_region {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb watch:=
exists X base len prior address lo items,
runtime_tables_owning s bs tx msg fence first X /\X base len /\w2n msg+176<=w2n base /\contained_word base len watch /\
(forall q,List.In q items ->apart_from X q) /\
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Definition setter_rows {F} lower (s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target kb:=
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
read_indexes s bs tx /\
(exists prior address lo items,floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) /\
forall account after v,reached (function_body guestFn_set_storage) s(function_body guestFn_get_account_optional)account ->
state_frame account=state_frame s ->has_word account(strlit "addr")target ->
evaluate(function_body guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->lower<=clock after ->
forall prior address lo items,floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
floored_rows after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.


Theorem receipt_write_entry {F}(h x:state 64 F) ev cm target kb site args p ls rt v z lower
bs pl rows n bo arr tx log builder msg fence first:
let s:=set_locals ls(dec_clock x)in
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz1d0.entry_call x(strlit "set_storage")args p ls rt ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(separated_block_account_key bs target \/created_key s bs tx msg fence first target) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
setter_rows lower s bs pl rows n bo arr tx log builder msg fence first target kb ->
receipt_write_layout s msg /\
(forall watch,setter_region s bs pl rows n bo arr tx log builder msg fence first kb watch ->
receipt_write_packet_layout s msg watch).
Proof.
intros s Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Query Run Time (Tables & Ix & Initial & Post).
destruct(located_write_entry h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
assert(ModeKey:(created_key s bs tx msg fence first target /\read_indexes s bs tx) \/
(account_key_phase true s tx target /\account_block_key s bs target /\
(w2n target<=w2n log \/ (w2n heap_limit<=w2n target /\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qz11a8.lookup_key s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(key_facts_of_lookup s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb.
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
destruct Initial as(prior & address & lo & items & Rows).
exists prior,address,lo,items.
exact(Post account after rv Reach Same Arg Read (N.le_trans _ _ _ Time
(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run Read)) prior address lo items Rows).
- intros watch (X & base & len & prior & address & lo & items & RT & Own & High & CellW & Away & Rows).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb,X,base,len.
refine(conj RT(conj Own(conj High(conj CellW _)))).
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
exists prior,address,lo,items;refine(conj Away _).
exact(Post account after rv Reach Same Arg Read (N.le_trans _ _ _ Time
(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run Read)) prior address lo items Rows).
Qed.
End Qz2ebd.

Module Qz2ebe.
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
Import Qz1cd0 Qz228a Qz22cc Qz2147 Qz1a70 Qz2359 Qz1d89 Qz10bb Qzd Qz45e Qz1a9c Qz1eda Qzd6c Qz11a8 Qz7ca Qz30f Qz1d0 Qz1170 Qz2ebd Qz1e3 Qz1029 Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* Use the same journal and storage rows at entry and after the optional
   account lookup. The key may live in the heap of a newly created frame. *)
Theorem setter_rows_from_entry input ctxt s0 k lower s bs pl rows n bo arr tx log builder msg fence first target kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_set_storage)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(separated_block_account_key bs target \/created_key s bs tx msg fence first target) ->
read_indexes s bs tx ->
(exists prior address lo items,floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) ->
setter_rows lower s bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Query Ix Initial.
pose proof Initial as(p0 & a0 & l0 & i0 & Rows).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
refine(conj Tables(conj Ix(conj Initial _))).
clear Rows.
intros account after v At Entry Arg Run Time prior address lo items Rows.
pose proof(rows_frame_step s account bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Entry Rows)as Ra.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(read_indexes_state_frame s account bs tx Entry Ix)as Ia.
destruct Query as[Sep|Created].
- assert(Mode:Qz11a8.lookup_key account bs tx target).
{ destruct Sep as[Early|High];[|now left].
pose proof Ra as(_ & (_ & _ & _ & _ & _ & Ta & _) & _).
exact(transfer_low_key account bs pl rows n bo arr tx log builder msg fence first target Ta Ia Early). }
destruct(key_facts_of_lookup account bs tx target Ia Mode)as(T & Bl).
exact(optional_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
- pose proof(created_key_keep s account bs tx msg fence first target
(preserve_reservations_frame s account bs tx msg fence first Entry) Created)as Ca.
destruct(created_key_reads account bs tx msg fence first target Ca Ia)as(T & Bl).
exact(resident_rows input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
Qed.

Definition setter_input {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb :=
read_indexes x bs tx /\
exists prior address lo items,floored_rows x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Theorem setter_at_call input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_op_sstore)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "set_storage")args ->
Qz1d0.entry_call x(strlit "set_storage")args body ls rt ->
body=function_body guestFn_set_storage ->
(separated_block_account_key bs target \/created_key x bs tx msg fence first target) ->
setter_input x bs pl rows n bo arr tx log builder msg fence first kb ->
let en:=set_locals ls(dec_clock x)in
(separated_block_account_key bs target \/created_key en bs tx msg fence first target) /\
setter_rows lower en bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Lex Here En -> Q (Ix & prior & address & lo & items & Rows) en.
assert(Query:separated_block_account_key bs target \/created_key en bs tx msg fence first target).
{ destruct Q as[A|A];[now left|right].
exact(created_key_keep x en bs tx msg fence first target (preserve_reservations_frame x en bs tx msg fence first eq_refl) A). }
split;[exact Query|].
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Here En)as Visit.
refine(setter_rows_from_entry input ctxt s0 k lower en bs pl rows n bo arr tx log builder msg fence first target kb
D (Qz1e3.reached_trans _ _ _ _ _ _ Site Visit) U P Low B L Query (read_indexes_state_frame x en bs tx eq_refl Ix) _).
exists prior,address,lo,items.
exact(rows_frame_step x en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L eq_refl Rows).
Qed.
End Qz2ebe.

Module Qz2ebf.
Import Qza12.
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
Import Qz1cd0 Qz228a Qz22cc Qz2147 Qz1a70 Qz2359 Qz1d89 Qz10bb Qzd Qz45e Qz1a9c Qz1eda Qzd6c Qz11a8 Qz7ca Qz30f Qz1d0 Qz1170 Qz2ebd Qz1e3 Qz1029 Qz15.
Import Qzd77 Qz2162 Qz24a0 Qz1f2f Qz1d8a Qz1f2b Qze13 Qzd5 Qz2ebe Qza01 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

(* A created address and the packet reservations travel along the
   same execution. Keep the whole frame rule for later clients. *)
Definition row_guard:=word 64 ->list table_instance ->Prop.
Definition guarded_input {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb (Gd:row_guard) :=
read_indexes x bs tx /\
exists prior address lo items,Gd address items /\
floored_rows x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Definition setter_origin (F:Type):= ((state 64 F * word 64) * row_guard)%type.
Definition setter_mode {F}(x:state 64 F)bs tx msg fence first (origin:setter_origin F):=
preserves_reservations (fst(fst origin)) x bs tx msg fence first /\
(separated_block_account_key bs (snd(fst origin)) \/created_key x bs tx msg fence first (snd(fst origin))).

Lemma setter_mode_keep {F}(x y:state 64 F)bs tx msg fence first origin:
preserves_reservations x y bs tx msg fence first ->
setter_mode x bs tx msg fence first origin ->setter_mode y bs tx msg fence first origin.
Proof.
intros Pass (Before & Key).
split;[exact(preserve_reservations_trans _ _ _ _ _ _ _ _ Before Pass)|].
destruct Key as[Old|New];[now left|right].
exact(created_key_keep x y bs tx msg fence first _ Pass New).
Qed.

Section Step.
Context {F:Type}(bs pl rows:word 64)(n:word 64)(bo arr tx log:word 64)
(builder:Qzd77.builder_region)(msg fence first kb:word 64)(origin:setter_origin F).
Local Abbreviation Input:=(fun x:state 64 F=>guarded_input x bs pl rows n bo arr tx log builder msg fence first kb (snd origin)).
Local Abbreviation Mode:=(fun x:state 64 F=>setter_mode x bs tx msg fence first origin).

Lemma setter_buffer_step (x y:state 64 F):
88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n heap_limit ->memory y a=memory x a) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52) ->
Input x ->Mode x ->Input y /\Mode y.
Proof.
intros Low Fit Order Gap After G D B W (Ix & prior & address & lo & items & OK & Rows) Query.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split;[exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
Tables Ix ltac:(lia) Order G D B W)|].
exists prior,address,lo,items;split;[exact OK|].
destruct Order as(Before & _).
destruct W as[Heap|[Early|Key]].
+ exact(operand_rows x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(lia) After (conj G(conj D(conj B Heap))) Rows).
+ exact(evm_buffer_rows x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia) ltac:(lia) After G D B Early Rows).
+ exact(key_buffer_rows x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before Gap After G D B Key Rows).
- refine(setter_mode_keep x y bs tx msg fence first origin
(buffer_reservations x y kb bs pl rows n bo arr tx log builder msg fence first Tables Low Fit Order G D B _) Query).
intros a End Away Clear;destruct W as[Heap|[Early|Key]];[exact(Heap a End)|exact(Early a Away)|exact(Key a Clear)].
Qed.
End Step.
End Qz2ebf.

Module Qz2ec0.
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
Import Qz1cd5 Qz1f5c Qz2e75 Qzd81 Qz1a9f Qzc46 Qz18cd Qza12 Qz819 Qze13 Qzc42 Qza0c.
Open Scope N_scope.

(* Before relocation, all cache segments end before the block record.
   The runtime group already reserves the entire band below this record. *)
Lemma receipt_cache_initial {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Low Placed (hp & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & Bs & Ts &
Bl & Tx & W & Group & ND & Bounds).
pose proof(cache_regions_fit s bs ws item Low C)as Fit.
exists ws,item;split.
{ intros c len Seg;destruct(Fit c len (or_intror Seg))as(_ & _ & End);unfold segment_apart;lia. }
split;[exact Placed|];split.
{ exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(cache_regions_frame s s bs hp ws item C ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ (proj2 Group))(conj ND _))))))))))))))).
- intros r I;destruct(proj1 Group r I)as(R & Sep);split;[exact R|].
intros b len c k [Old|Cache] Seg;[exact(Sep b len c k Old Seg)|].
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r c k Group I Seg).
specialize(Fit b len Cache);left;lia.
- intros b len [Old|Cache];[exact(Bounds b len Old)|].
specialize(Fit b len Cache);lia.
Qed.




(* Earlier growth stays valid for a subsequent freshly allocated tx. *)
Lemma receipt_cache_fresh_tx {F}(s:state 64 F)hp bs tx msg tx' msg' item:
cache_record_gaps bs tx msg item ->instance_ready s hp item ->
w2n hp<=w2n tx' ->w2n tx'+72<=w2n msg' ->cache_record_gaps bs tx' msg' item.
Proof.
intros Old Ready Floor Gap b len Seg.
split;[exact(proj1(Old b len Seg))|].
pose proof(instance_span s hp item b len Ready Seg);unfold segment_apart;lia.
Qed.
End Qz2ec0.

Module Qz2ec1.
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
Import Qz255a Qz21ce Qz1f6b Qz1f73 Qz12c Qz1f6e Qz36a Qzd9f Qz1af3 Qz1928 Qz1cb4.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import ListNotations.

(* Both LOG and SELFDESTRUCT write into the active frame's packet. Only
   heap allocations need a lower bound relative to the root message. *)
Definition receipt_packet_floor {F}(x:state 64 F) ev (msg:word 64):=
forall b len,packet_allocations x ev b len ->w2n msg+176<=w2n b.




Lemma packet_floor_log {F}(x s:state 64 F) ev msg Q:
memory s=memory x ->receipt_packet_floor x ev msg ->owned_merge_log s ev Q ->
forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data.
Proof.
intros E Floor (l & data & count & cap & Slot & (Ptr & _ & Size) & _ & _ & _ & _ & Bound & _) l' d S D Low.
rewrite Slot in S;injection S as <-;rewrite Ptr in D;injection D as <-.
apply(Floor data (8*cap));right;exists l,cap.
unfold gas_cell in Slot,Ptr,Size;rewrite E in Slot,Ptr,Size.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
exact(conj Slot(conj Ptr(conj Size(conj Small(conj Low eq_refl))))).
Qed.
End Qz2ec1.

Module Qz2ec2.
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
Import SourceSemantics.
Import Parameters.

Import Qz1f73 Qz21d5 Qz21d2 Qz12c Qzd Qz257 Qz37d Qz13c3 Qz96 Qz2d0 Qz136 Qz1b20 Qzd9f Qz26 Qz169f Qz377 Qz1e Qz2c4 Qz1b17 Qz2ef Qz7ca Qz1ba6 Qz1b4a Qz375 Qz1dd Qz1b41 Qz95c Qz1d0 Qza0 Qza1 Qz1930 Qz312 Qz1b3c Qzf Qz15 Qz13c7 Qz1e2 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.







Import Qz2ec1 Qz36a Qz2df Qz782 Qz1ba7 Qz352 Qz1b21 Qz1f6e Qz12c.

Definition receipt_packet_stack {F}(x:state 64 F) msg:=
forall ev rec tail,current_chain x ev rec tail ->
forall p r,List.In (p,r)((ev,rec)::tail) ->receipt_packet_floor x p msg.

Lemma receipt_packet_start {F}(head:state 64 F) msg:
root_structure(initial_frames head) ->beacon_packet_fields head ->
receipt_packet_stack (initial_frames head) msg.
Proof.
intros(e & top & E & R & Tag) Fields ev rec tail (A & C & Ch) p r I.
rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
pose proof(chain_determined _ e top _ Ch _(spill_root(initial_frames head)e top Tag))as Eq.
injection Eq as ->;destruct I as[Pair|[]];injection Pair as <- <-.
destruct(Fields e top E R)as(l & _ & _ & Slot & Scr & _ & Above).
intros b len Hit;change(packet_allocations head e b len)in Hit.
destruct Hit as[D|(v & cap & Name & Data & _ & _ & Low & _)].
- exfalso;exact(scratch_owned_no_relocation head e b len Scr D).
- rewrite Slot in Name;injection Name as <-;pose proof(Above b Data);lia.
Qed.
End Qz2ec2.

Module Qz2ec3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qzf76 Qz1f6f Qz20d3 Qz207c Qz1f73 Qz12c Qz13e7 Qz13e2 Qz1b30 Qz1f6e Qz96 Qz136 Qz1b20 Qz36a Qzd9f Qz13b8 Qz2df Qz1b17 Qz1c59 Qzf0e Qza0 Qz782 Qzf Qz352 Qz363 Qz1b1f.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Definition ample_log {F}(s:state 64 F) ev:=
forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
gas_cell s l 16<>panSem.Word(n2w 1).

(* Every packet in the chain can be resumed. Its heap allocations
   follow the still-live allocations of every older frame. *)
Fixpoint packet_order {F}(s:state 64 F)(frames:list(word 64*word 64)):Prop:=
match frames with
| []=>True
| (ev,_)::tail => ample_log s ev /\packet_order s tail /\
forall b len,packet_allocations s ev b len ->
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n b
end.

Definition receipt_order {F}(s:state 64 F):=
forall ev rec tail,current_chain s ev rec tail ->packet_order s ((ev,rec)::tail).

Lemma receipt_order_start {F}(head:state 64 F):
root_structure(initial_frames head) ->beacon_packet_fields head ->receipt_order(initial_frames head).
Proof.
intros(e & top & E & R & Tag) Fields ev rec tail (A & C & Ch).
rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
pose proof(chain_determined _ e top _ Ch _(spill_root(initial_frames head)e top Tag))as Eq.
injection Eq as ->.
destruct(Fields e top E R)as(l & _ & _ & Slot & _ & Cap & _).
split;[|split;[exact Logic.I|intros b len Item p r []]].
intros q d Name _;change(gas_cell head e 88=panSem.Word q)in Name;rewrite Slot in Name;injection Name as <-.
change(gas_cell head l 16<>panSem.Word(n2w 1));rewrite Cap;discriminate.
Qed.

Lemma receipt_order_log {F}(s:state 64 F) ev rec tail l:
receipt_order s ->current_chain s ev rec tail ->xinv ev rec tail l s ->
log_tail_apart s ev tail /\gas_cell s l 16<>panSem.Word(n2w 1).
Proof.
intros Order Chain (_ & ((tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(q & data & n & cap & Slot & (Data & _) & _) & _) & _) & _ & L).
destruct(Order ev rec tail Chain)as(Big & _ & Older).
split.
- intros h d c A B C Small Low p r b len I R;right.
exact(Older d (8*c) (or_intror(ex_intro _ h(ex_intro _ c(conj A(conj B(conj C(conj Small(conj Low eq_refl))))))))
p r I b len (or_introl R)).
- rewrite L in Slot;injection Slot as <-;exact(Big l data L Data).
Qed.

Lemma packet_order_back {F}(s t:state 64 F) frames:
packet_order s frames ->
(forall p r,List.In(p,r)frames ->ample_log s p ->ample_log t p) ->
(forall p r,List.In(p,r)frames ->forall b len,packet_allocations t p b len ->packet_allocations s p b len) ->
packet_order t frames.
Proof.
induction frames as[|[e c] tl IH];[intros;exact Logic.I|].
intros(Big & Old & Before) Next Back;split;[exact(Next e c (or_introl eq_refl) Big)|].
split.
- exact(IH Old (fun p r I=>Next p r(or_intror I))(fun p r I=>Back p r(or_intror I))).
- intros b len A p r I a n B;exact(Before b len (Back e c (or_introl eq_refl)b len A)
p r I a n (Back p r (or_intror I)a n B)).
Qed.

Lemma ample_parked {F}(s t:state 64 F) ev parent previous:
above_active_frame s t ev ->frame_record parent ->w2n ev+280<=w2n previous ->
full_packet s parent previous ->ample_log s parent ->ample_log t parent.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) Big h d Name Data Cap.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell t p i=gas_cell s p i).
{ intros p i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in Name by lia;rewrite L in Name;injection Name as <-.
rewrite High in Data,Cap by lia;exact(Big l d L Data Cap).
Qed.

Lemma receipt_order_advance {F}(s t:state 64 F) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->receipt_order s ->startup_stack t ev rec ->observed_equal s t ev rec ->
(ample_log s ev ->ample_log t ev) ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len \/
forall p r,List.In(p,r)tail ->forall a n,packet_allocations s p a n ->w2n a+n<=w2n b) ->
receipt_order t.
Proof.
intros Current N Full Old (Et & Ct & _) Obs Big Advance e top rest (E & R & Chain).
pose proof(proj2(proj2 Current))as C.
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
destruct(Old ev rec tail Current)as(Ample & Prior & Before).
assert(Back:forall p r,List.In(p,r)tail ->forall b len,packet_allocations t p b len ->packet_allocations s p b len).
{ intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(parked_allocations_high s t ev p r High Fr Above (Full p r I)). }
split;[exact(Big Ample)|];split.
- refine(packet_order_back s t tail Prior _ Back).
intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
exact(ample_parked s t ev p r High Fr Above (Full p r I)).
- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|exact(Fresh p r I a n Back)].
Qed.

Lemma receipt_order_frame {F}(s t:state 64 F):
state_frame t=state_frame s ->receipt_order s ->receipt_order t.
Proof.
intros Eq Old ev rec tail (E & R & Ch).
rewrite(f_equal (@globals 64 _) Eq:globals t=globals s)in E,R.
pose proof(spill_chain_memory t s ev rec _ (eq_sym (f_equal (@memory 64 _)Eq)) Ch)as Chain.
refine(packet_order_back s t _ (Old ev rec tail (conj E(conj R Chain))) _ _).
- intros p r I Big;change(ample_log(state_frame t)p);rewrite Eq;exact Big.
- intros p r I b n A;change(packet_allocations(state_frame s)p b n);rewrite <-Eq;exact A.
Qed.

Lemma ample_headers {F}(s t:state 64 F) ev rec:
active_child s ev ->active_child t ev ->frame_record ev ->full_packet s ev rec ->
(forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
ample_log s ev ->ample_log t ev.
Proof.
intros A B Fr Full Keep Big.
assert(Unique:forall e,active_child t e ->e=ev)by(intros e E;unfold active_child in B,E;rewrite B in E;now injection E).
refine(capacity_headers s t ev rec A Unique _ Fr Full Keep ev B).
intros e E;unfold active_child in A,E;rewrite A in E;injection E as <-;exact Big.
Qed.
End Qz2ec3.

Module Qz2ec4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qzf76 Qz22f3 Qz1d88 Qz20ae Qz207c Qz22f4 Qz22f5 Qz1c18 Qz1c10 Qz12c Qz13e7 Qz13e2 Qz1418 Qz13eb Qz1b30 Qz200 Qz96 Qz1b20 Qz36a Qzd9f Qz1e Qz13b8 Qzfa Qz1b17 Qz1928 Qz1c05 Qzf0e Qz2ec1 Qz2ec2 Qz13fd Qz1b21 Qzf Qz1fe9 Qz1925 Qz352 Qz363 Qz1a0 Qz1b1f Qz9b.
Import Qz1b27 Qz1b26 Qz1b1a Qz819 Qz1c07.
Import Qz1f6e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.

(* Keep the segment property fixed across non-allocating instructions.
   This also transports ownership witnesses indexed by the input state. *)
Definition packet_segments {T}(x:state 64 T)(Q:word 64->N->Prop):=
forall ev rec tail,current_chain x ev rec tail ->
forall p r,List.In (p,r)((ev,rec)::tail) ->
forall b len,packet_allocations x p b len ->Q b len.

Definition above_message (msg b:word 64) (_:N):=w2n msg+176<=w2n b.

Lemma packet_survivor (s t:S) ev rec tail root stack PropertyOfSegment:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->packet_segments s PropertyOfSegment ->
startup_stack t ev rec ->observed_equal s t ev rec ->
(forall b len,packet_allocations t ev b len ->PropertyOfSegment b len) ->packet_segments t PropertyOfSegment.
Proof.
intros Current N Full Old (Et & Ct & _) Obs Advance e top rest (E & R & Chain).
pose proof(proj2(proj2 Current))as C.
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ C
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
intros p r [Pair|I].
- injection Pair as <- <-;exact Advance.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
intros b len Alloc;exact(Old ev rec tail Current p r (or_intror I) b len
(parked_allocations_high s t ev p r High Fr Above (Full p r I) b len Alloc)).
Qed.

Import Qz2ec3.
Definition ordered_segments (s:S) Q:=packet_segments s Q /\receipt_order s.

Lemma ordered_steady (s t:S) ev rec tail root stack Q:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
tail_full s tail ->ordered_segments s Q ->startup_stack t ev rec ->observed_equal s t ev rec ->
(ample_log s ev ->ample_log t ev) ->
(forall b len,packet_allocations t ev b len ->packet_allocations s ev b len) ->
ordered_segments t Q.
Proof.
intros C N Tl (Old & Order) St Obs Cap Back.
split.
- refine(packet_survivor s t ev rec tail root stack Q C N Tl Old St Obs _).
intros b len A;exact(Old ev rec tail C ev rec (or_introl eq_refl) b len (Back b len A)).
- exact(receipt_order_advance s t ev rec tail root stack C N Tl Order St Obs Cap
(fun b len A=>or_introl(Back b len A))).
Qed.

Lemma packet_bank_dispatch (s t:S)ev rec tail root stack l (op:word 8) hp PropertyOfSegment:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
extended_bank_byte(w2n op)=true ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
evaluate(frame_dispatch_call,s)=(None,t) ->current_chain s ev rec tail ->
ordered_segments s PropertyOfSegment ->xinv ev rec tail l t /\observed_equal s t ev rec /\ordered_segments t PropertyOfSegment.
Proof.
intros H Max Check Fetch M N X Run Chain Old.
pose proof(proj1 X)as Exec.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(logFields_refl s ev))Run)as(_ & _ & _ & Logs).
destruct(xinv_extended_bank_byteQ(relocated_segment s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(fun b len R=>R))Run)as(Xt & Del).
destruct(extended_bank_byte_frame s t ev rec hp (w2n op) Check Fetch M Fr Low Gap H Max Exec Run)as(End & Obs).
split;[exact Xt|split;[exact Obs|]].
refine(ordered_steady s t ev rec tail root stack PropertyOfSegment Chain N (proj1(proj2(proj1(proj2 X)))) Old (proj1 End) Obs _ _).
- intros Big h d P D Cap;destruct(Logs h d 1 P D Cap)as(A & B & K);exact(Big h d A B K).
- intros b len Item.
destruct Item as[S|(header & cap & Slot & Data & Size & Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P & R & C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.

Lemma packet_short_dispatch (en out:S)root stack ev rec tail l (op:word 8) hp PropertyOfSegment:
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
(early_dispatch_exit en op \/short_stack_at en op) ->
eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped en ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l en ->
evaluate(frame_dispatch_call,en)=(None,out) ->current_chain en ev rec tail ->
ordered_segments en PropertyOfSegment ->xinv ev rec tail l out /\observed_equal en out ev rec /\ordered_segments out PropertyOfSegment.
Proof.
intros Hp Hi Short Fetch M N Live Call Chain Old.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof Ps as(Act & Tl & _).
pose proof(executing_stack_floor en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
change(w2n hp<=scratchStart)in Hi.
destruct(short_keeps_headers en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J & Cells).
assert(Foot:(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(early_exit_frame_catalog en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(short_stack_frame_catalog en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys & W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->gas_cell out ev i=gas_cell en ev i).
{ intros i I;destruct(operand_header ev rec i Fe Gap I);now apply Cells. }
assert(Bank:bank_words en out ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(early_bank en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold active_child in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(short_operand_dispatch_bank en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo & Obs).
assert(Own:forall a,owned_packet_cell en ev a ->memory out a=memory en a).
{ intros a A;destruct(active_cell_shape_hp en ev rec hp a(full_pair en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(anc_active_cell ev rec a Fe Low Gap X)as(_ & Hd & _).
destruct X as[(_ & Lt & _)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite frame_slot_offset in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split;[exact Wo|split].
2:{ split;[intros b c B C;apply Pl;[rewrite <- (Fields 8) by auto;exact B|rewrite <- (Fields 232) by auto;exact C]|rewrite Fields by auto;exact L88]. }
apply(packet_state_precise en out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- exact Own.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite frame_slot_offset in A by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia].
- intros p r b len I Rs x Cw.
destruct(reserved_allocated en p r b len x (full_pair en p r(Tl p r I)) Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;apply W;lia. }
split;[exact Obs|].
exact(ordered_steady en out ev rec tail root stack PropertyOfSegment Chain N Tl Old (proj1 Wo) Obs
(ample_headers en out ev rec Ev (proj1(proj1 Wo)) Fe Act (fun a A _=>Own a A))
(active_packet_back en out ev rec Act Own)).
Qed.

Import Qz1c04 Qz24ed Qz1bf1 Qz1414 Qz1d0 Qz15 Qzeeb Qzeec.
Local Opaque opcode_effect_check stack_effect.

Lemma packet_unchanged (s t:S) ev rec tail root stack l PropertyOfSegment:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->ordered_segments s PropertyOfSegment ->bank_words s t ev rec ->
(forall a,owned_packet_cell s ev a ->memory t a=memory s a) ->
ordered_segments t PropertyOfSegment.
Proof.
intros C N (_ & (Act & Tl & _) & _) Old (Exec & Obs) Keep.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
exact(ordered_steady s t ev rec tail root stack PropertyOfSegment C N Tl Old (proj1 Exec) Obs
(ample_headers s t ev rec (proj1 C) (proj1(proj1 Exec)) Fr Act (fun a A _=>Keep a A))
(active_packet_back s t ev rec Act Keep)).
Qed.

Theorem packet_priced input ctxt s0 k (s t:S) root stack ev rec tail (op:word 8) hp l PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
priced_stack_at s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
mapped s ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->current_chain s ev rec tail ->
evaluate(frame_dispatch_call,s)=(None,t) ->ordered_segments s PropertyOfSegment ->xinv ev rec tail l t /\observed_equal s t ev rec /\ordered_segments t PropertyOfSegment.
Proof.
intros D start Site Price Fetch M N X Hp Hi C Call Old.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(B:extended_bank_byte(w2n op)=true ->xinv ev rec tail l t /\observed_equal s t ev rec /\ordered_segments t PropertyOfSegment)
by(intro Test;exact(packet_bank_dispatch s t ev rec tail root stack l op hp PropertyOfSegment Hp Hi Test Fetch M N X Call C Old)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[[cond Jump]|[ex E]]]]]]|Short].
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check.
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push.
- apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap.
- change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite LoadOp in Fetch.
split;[exact(calldata_xinv input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)|].
split;[exact(proj2(calldata_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call))|].
exact(packet_unchanged s t ev rec tail root stack l PropertyOfSegment C N X Old
(calldata_frame_bank input ctxt s0 k s t ev rec D Site Fetch M Fr Gap (proj1 X) Call)
(calldata_owned input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)).
- change(eval s frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Jump in Fetch.
split;[exact(jump_xinv cond s t root stack ev rec tail l Fetch M N X Call)|].
split;[exact(proj2(jump_frame_banks cond s t ev rec Fetch M Fr Gap (proj1 X) Call))|].
exact(packet_unchanged s t ev rec tail root stack l PropertyOfSegment C N X Old
(jump_frame_banks cond s t ev rec Fetch M Fr Gap (proj1 X) Call)
(jump_owned cond s t root stack ev rec tail l Fetch M N X Call)).
- apply B;rewrite E;destruct ex;reflexivity.
- exact(packet_short_dispatch s t root stack ev rec tail l op hp PropertyOfSegment Hp Hi Short Fetch M N X Call C Old).
Qed.
End Qz2ec4.

Module Qz2ec5.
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
Import Qz21dd Qz1f6b Qz1f73 Qz1f6e Qz36a Qz2df Qz1c5b Qz2ec4 Qz2ec2 Qz1cb4 Qz1ba7 Qz782 Qzf20.
Open Scope N_scope.
Import ListNotations.

(* One runtime witness covers every packet, including suspended frames. *)
Definition packet_owner {F}(x:state 64 F)bs tx msg fence first:=
exists owns,runtime_tables_owning x bs tx msg fence first owns /\
packet_segments x owns.

Lemma packet_owner_start {F}(head:state 64 F)bs tx msg fence first owns:
root_structure(initial_frames head) ->beacon_packet_fields head ->
runtime_tables_owning (initial_frames head) bs tx msg fence first owns ->
packet_owner (initial_frames head) bs tx msg fence first.
Proof.
intros Root Fields Rt;exists owns;split;[exact Rt|].
intros ev rec tail Chain p r I b len Item.
(* The initial bound holds for every base, including b itself. *)
pose proof(receipt_packet_start head b Root Fields ev rec tail Chain p r I b len Item);lia.
Qed.

Lemma packet_owner_move {F}(x y:state 64 F)bs tx msg fence first:
packet_owner x bs tx msg fence first ->
preserves_regions x y bs tx msg fence first ->
(forall Q:word 64->N->Prop,packet_segments x Q ->packet_segments y Q) ->
packet_owner y bs tx msg fence first.
Proof.
intros(owns & Rt & Old) Move Keep.
destruct(Move owns Rt)as(more & R & Sub).
exists more;split;[exact R|].
intros ev rec tail Chain p r I b len Item.
exact(Sub b len (Keep owns Old ev rec tail Chain p r I b len Item)).
Qed.

Theorem packet_owner_reserved {F}(start x:state 64 F)bs tx msg fence first:
packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->
reserved_full_head start x bs tx msg fence first /\
forall ev rec tail,current_chain x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
reserved_log x bs tx msg fence first p.
Proof.
intros Full Floor (owns & R & All).
split.
- split;[exact Full|];intros ev rec tail C;exists owns;split;[exact R|].
intros p r I b len D.
exact(conj(All ev rec tail C p r I b len (or_introl D))
(Floor ev rec tail C p r I b len (or_introl D))).
- intros ev rec tail C p r I l data cap Slot Data Size Small Low.
assert(Item:packet_allocations x p data (8*cap)).
{ right;exists l,cap;exact(conj Slot(conj Data(conj Size(conj Small(conj Low eq_refl))))). }
split;[exact(Floor ev rec tail C p r I data _ Item)|].
exists owns;exact(conj R(All ev rec tail C p r I data _ Item)).
Qed.
End Qz2ec5.

Module Qz2ec6.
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
Import Qzd80 Qz193b Qz1a94 Qzd77 Qz190f Qz174a Qz1937 Qzd6c Qz281 Qz1e Qzf0f Qz169b Qzf20 Qzf Qz848 Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma group_separated {F}(x:state 64 F)tx log b len:
journal_group x log b len ->journal_separated x tx log b len.
Proof.
intros(h & items & count & _ & _ & _ & N & Gr & _ & Cover & _) cnt i hp r E Lt Slot H Ready _.
rewrite N in E;injection E as <-.
pose proof(Cover i _ Lt Slot)as Inside;apply in_map_iff in Inside as(q & A & I).
destruct(proj1 Gr q I)as(Rq & Aq).
assert(q=r)by(exact(reusable_address_unique x h hp q r Rq Ready A));subst q.
intros c k S;exact(Aq b len c k (or_introl(conj eq_refl eq_refl)) S).
Qed.

Lemma replay_live_end {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->caller_table_links en ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
rollback_live last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links (Before & After & Bo & Arr & _) (rn & prior & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) W.
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
pose proof(restore_head_live_p en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia) Ord Low Cap N Dir Hist Regs Before ltac:(lia) Rt O Ext Cv W)as(cnt & items & Next).
exists cnt,prior,items;exact Next.
Qed.

Lemma replay_separation_end {F}(x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first owns b len:
rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first ->
runtime_tables_owning x bs tx msg fence first owns ->owns b len ->
journal_separated x tx log b len ->group_pass x y log ->journal_separated y tx log b len.
Proof.
intros(rn & prior & items & Live) Rt O Sep Group.
pose proof(tracked_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(fun _=>False) (ex_intro _ rn (ex_intro _ items Live)) Rt O Sep
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Low & Size & End).
apply group_separated;refine(proj1(Group b len (fun _=>False) Low Size _ G)).
intros hp H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H as <-.
Qed.
End Qz2ec6.

Module Qz2ec7.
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
Import Qz18b7 Qz193b Qz1a94 Qz1a82 Qzd77 Qz47d Qz190f Qz174c Qz174a Qz96 Qz136 Qz1b20 Qz36a Qz281 Qz1e Qza0 Qz1a95 Qz2ec5 Qz2ec6 Qz1ba7 Qz1b21 Qz169b Qzf Qz1a0 Qz18b3 Qz9b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Definition parked_journal {F}(x:state 64 F) (frames:list(word 64*word 64)) bs pl rows n bo arr tx log buf msg fence first:Prop:=
(exists address,rollback_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first) /\
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment x p b len ->journal_separated x tx log b len).

Lemma parked_journal_end {F}(x mid ep en:state 64 F) child rec frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->current_chain x child rec frames ->packet_owner x bs tx msg fence first ->
(forall p q,List.In(p,q)frames ->frame_record p) ->tail_full x frames ->
caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
state_frame mid=state_frame x ->
evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->
state_frame en=state_frame ep ->
parked_journal x frames bs pl rows n bo arr tx log buf msg fence first ->
parked_journal en frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M C (owns & Rt & Seg) Frames Pack Links Bounds Mid Call End ((address & Live) & Sep).
assert(Mm:mapped mid)by(change(mapped(state_frame mid));now rewrite Mid).
assert(Path:exists e last,state_frame e=state_frame x /\witer journal_guard journal_body e last /\state_frame en=state_frame last).
{ destruct(epilogue_exit mid ep (proj1 Mm) Call)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- exists mid,mid;exact(conj Mid(conj (wi0 _ _ mid)(eq_trans End Eq))).
- exists e,last;split;[now rewrite Fe,Mid|split;[exact W|now rewrite End,Fl]]. }
destruct Path as(e & last & Xe & W & Ye).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Xe).
pose proof(caller_table_links_frame x e Xe Links)as Le.
pose proof(rollback_live_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Re.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)
as(_ & _ & H & _ & Groups).
split.
- exists address;exact(rollback_live_frame last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ye
(replay_live_end e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)).
- pose proof(proj1(epilogue_trans x e en(epilogue_frame x e Xe)(epilogue_trans e last en H(epilogue_frame last en Ye))))as High.
intros p q I b len L.
destruct(Frames p q I)as(P & Roof & _).
destruct(Pack p q I)as(tab & k & nodes & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _).
change scratchEnd with 2965299200 in Roof;change(w2n heap_limit)with scratchStart in High.
assert(Back:relocated_segment x p b len).
{ refine(relocated_back_five x en p tab b len Pub _ _ L).
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i [<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite frame_slot_offset by(pose proof(w2n_lt p);lia);lia. }
refine(replay_separation_end x en bs pl rows n bo arr tx log buf address msg fence first owns b len Live Rt
(Seg child rec _ C p q (or_intror I) b len (or_introl Back)) (Sep p q I b len Back) _).
apply(pass_end x last en log Ye).
intros base size extra Low Size Fit Gr.
assert(Bound:forall h,heap_ptr_at e h ->w2n base+size<=w2n h).
{ intros h Ptr;apply Fit;unfold heap_ptr_at in Ptr;now rewrite(f_equal globals Xe:globals e=globals x)in Ptr. }
destruct(Groups base size extra Low Size Bound (Qz193b.group_frame x e _ _ _ _ Xe Gr))as(G & Keep).
split;[exact G|intros a Cell;rewrite(Keep a Cell);now rewrite(f_equal memory Xe:memory e=memory x)].
Qed.
End Qz2ec7.

Module Qz2ec8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd80 Qz12c Qz116b Qz11e9 Qzd78 Qz1170 Qz769 Qzd81 Qzf Qza01 Qz848 Qzd7b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

(* The block's protected prefix rules out an earlier warm-table header. *)
Lemma runtime_handle_order {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall spec,List.In spec message_access_rows ->
w2n bs<=w2n(load_table(memory s)msg(record_offset spec)).
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) spec In.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(row_binding_member s msg message_access_rows warm spec Warm In)as(pr & actual & po & Eq & Slot & _).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
destruct Slot as(_ & Cell);unfold gas_cell in Cell;unfold load_table;rewrite Cell;cbn[theWord].
destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];
change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia.
Qed.

Definition live_lookup_core {F}(s:state 64 F):=
exists bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
linked_code_cache s tx (block_key_address bs) /\read_indexes s bs tx.

Lemma handles_from_core {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
live_lookup_core s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R (bs' & tx' & B & T & Rest).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
split;[exact(conj R Rest)|split].
- exact(runtime_handle_order s bs pl rows n bo arr tx log builder msg fence first R (Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(runtime_handle_order s bs pl rows n bo arr tx log builder msg fence first R (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End Qz2ec8.

Module Qz2ec9.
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
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15e8 Qz15e9 Qz15e4 Qz7b2 Qz7f2.
Import Qz15eb Qz15ec Qz15d8.
Import Qz824 Qz15d9 Qz15cf.
Import Qz15da Qz82b Qz1029 Qz12f2 Qz15ed.
Import Permutation.
Import Qz15f0 Qz15ef Qz19a Qz195.
Import Qz15f1 Qz15e5 Qza0f Qz1c0.
Import lemmas.
Import Qz525 Qz821 Qz524 Qz19a Qz19f.
Import Qzdf4 Qzdee Qzd6c Qzdba Qzd71 Qz12c Qz3c6.

Import Qz15f2.
Import Qze24 Qze32 Qz15fc Qz834 Qz82c.
Import Qz15fd Qzf26 Qze35 Qz1610 Qz1606 Qz817 Qze33 Qz15f5.
Import Qz1611 Qz1607 Qze6a Qz1605 Qz7f5 Qz2ef.
Import Qzd8d.
Import Qz1613 Qz1612 Qz1614.
Import Qzb1 Qz2c1 Qz161c.
Import Qz161e Qz161d.

Import Qz161f.
Import Qz1620 Qz1624 Qz1623 Qz1622 Qzc8c Qz306 Qz309 Qz248 Qz633 Qz432 Qz15.
Import Qz1629 Qz162a.
Import Qz162b Qzf8b Qzd6e Qz257 Qz9af.
Import Qz162c Qz157c Qzdf8 Qzc7.
Import Qz1630 Qz123c.
Theorem account_mark_framed_word {F}(s t:state 64 F)(block:bool)bs tx hp target addr b len x:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
leaf_table_slot s (if block then bs else tx)(if block then 72 else 8)(table_address target) ->
reusable_instance_ready s hp target ->apart_from(fun c k=>c=b /\k=len)target ->
mapped s ->has_word s(strlit "addr")addr ->evaluate(catalog_read_mark block,s)=(None,t) ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->contained_word b len x ->memory t x=memory s x.
Proof.
intros Hp Fit Ts Bs Slot Ready Sep M Addr Run Low Len End Cell.
set(kind:=if block then BlockRead else TransactionRead).
assert(Dest:eval s(writer_field kind)=Some(ValWord(table_address target))).
{ destruct block;[exact(withdrawal_field_value s "bs" bs 72 _ Bs Slot)|exact(withdrawal_field_value s "ts" tx 8 _ Ts Slot)]. }
change(evaluate(withdrawal_write_call kind (Var Local(strlit "addr"))(panLang.Const(n2w 1)),s)=(None,t))in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field kind;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=function_body guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Entry:state_frame en=state_frame s)by reflexivity.
assert(Tab:has_word en(strlit "t")(table_address target))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
assert(Able:reusable_instance_ready en hp target).
{ destruct Ready as(L & W & Wide & Rep);refine(conj L(conj W(conj Wide _))).
apply(reusable_contents_frame s en hp hp _ _ _ (table_lanes target)_ Rep(N.le_refl _)W eq_refl);[reflexivity|reflexivity|intros;reflexivity]. }
change(memory last x=memory en x);apply(separated_row_set_word en last hp target addr(n2w 1)v x Able Hp Fit M Tab K V Eval).
exists b,len;exact(conj Low(conj Len(conj End(conj (proj1(apart_as_segments _ _)Sep b len(conj eq_refl eq_refl)) Cell)))).
Qed.
End Qz2ec9.

Module Qz2eca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2ec9 Qzd80 Qz1f0e Qz1cdf Qz1f56 Qz1f5c Qz2118 Qz84d Qzc77 Qzd Qzb Qz1727 Qz1e Qzc75 Qza0 Qzd81 Qzf Qz819 Qzd7b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import SourceSemantics.
Lemma original_mark_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return v),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M (hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds) Addr Run a Low High.
destruct(row_binding_member _ _ _ _ account_index_table Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & Slot & _ & Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready & Clear).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Own)as(A & B & C).
cbn[function_body guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Mark & End).
rewrite(proj1(ret_const _ _ _ _ End)).
refine(account_mark_framed_word s mid true bs tx hp q addr (n2w 88)(w2n bs+80-88) a H Lim Ts Bs Slot Ready _ M Addr Mark A B C _).
- intros b len d size (-> & ->) Seg;exact(Clear _ _ _ _ Own Seg).
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem original_mark_forest {F}(s mark marked before:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first addr v:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->mapped mark ->state_frame mark=state_frame s ->has_word mark(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,mark)=(Some(panSem.Return v),marked) ->
state_frame before=state_frame marked ->
cache_prefix before ws item kb bs pl rows n bo arr tx log builder msg fence first ->
exists lo hi,88<=lo /\hi<=w2n ws /\published_witness_forest before ws lo hi.
Proof.
intros C Placed M Entry A Run Next Cb.
assert(R:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(cache_frame_eq s mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry C)
as(_ & _ & _ & hp & o & f & w & Lay & _);exists hp,o,f,w;exact Lay. }
pose proof(original_mark_slab mark marked bs pl rows n bo arr tx log builder msg fence first addr v M R A Run)as Keep.
pose proof(proj1 C)as(_ & _ & _ & _ & Base & _);unfold sourceBase in Base.
assert(P:cache_placed before ws bs).
{ apply(cache_placed_slab s before ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a L U;rewrite(f_equal (@memory 64 _) Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal (@memory 64 _) Entry:memory mark=memory s). }
destruct P as(lo & hi & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
destruct Cb as((top & _ & _ & _ & _ & Ready) & _ & _ & hp & o & f & w & (H & _ & Limit & BT & TF & FM & MF & FH & Bs & _) & _).
assert(Block:block_witness_forest before ws bs lo hi).
{ refine(forest_graph_frame before before ws bs lo hi bound kinds live child Graph Bs _ (proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
exists lo,hi;exact(conj Min(conj(proj2(proj2(proj2 Block)))(block_witness_forest_at_state before ws bs lo hi Block))).
Qed.
End Qz2eca.

Module Qz2ecb.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz2116 Qz2110 Qzff3 Qz2be Qz2e83 Qz45f Qz200 Qz342 Qz26 Qz1719 Qz9b0 Qz1e Qz1107 Qz2114 Qz7ca Qz7cd Qzc75 Qz13ec Qz1d0 Qz130e Qz1e3 Qzf Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition before_output_dispatch:=outside_names(map strlit ["process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).

Example dispatch_after_output_checked:
forallb(cut_entry alloc_output_mark invokes_dispatch before_output_dispatch)(functions guestAst)=true /\
before_cut alloc_output_mark invokes_dispatch before_output_dispatch Qz15.entry_call=true /\
before_cut alloc_output_mark invokes_dispatch before_output_dispatch frame_dispatch_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem dispatch_reader_ready input ctxt s0 k sys s lower ws lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz15.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->lower<=clock s ->
88<=lo ->hi<=w2n ws ->published_witness_forest s ws lo hi ->reader_ready s ws.
Proof.
intros D start main Sys At U P Work Time Lo High Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct dispatch_after_output_checked as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Sys)as(q & out & Mark & Init & Before).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Init Mark)as Member.
destruct block_output_dominates_messages as(_ & _ & _ & Unique & _).
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Before At)as Path.
split.
- refine(paired_source_arena storage_read_mark start s after_storage_mark lower (proj1 ProofBatch0093.Qz2116.read_excluded)(proj2 ProofBatch0093.Qz2116.read_excluded)
eq_refl eq_refl _ _ _ M Base U P _ (reached_trans _ _ _ _ _ _ Sys At) Time).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
+ vm_compute;reflexivity.
- split;[exact(output_descendant_sponge start out s output_init after_storage_mark M Base eq_refl Init Path)|].
destruct(output_descendant_root_constants start out output_init after_storage_mark s M Base eq_refl Init Path)
as(root & hash & nib & T & H & K & Low & End).
destruct Work as(_ & _ & _ & n & Kn & Fit).
pose proof(eq_trans(eq_sym K)(eq_trans (dispatch_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At) Kn))as E;injection E as <-.
exists lo,hi,root,hash;split;[exact Forest|].
split;[exact T|split;[exact H|]].
unfold sourceBase in Low;lia.
Qed.
End Qz2ecb.

Module Qz2ecc.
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
Import Qzd80 Qz1cd5 Qz1cdf Qz24aa Qz24b0 Qz1a70 Qzd Qzb Qz1cd4 Qz1e Qza0 Qza1 Qzf0f Qz2e9e Qz2e86 Qz18d2 Qza0f Qzf20 Qza12 Qz1a0.
Open Scope N_scope.

Lemma cache_word_frame {F}(s t:state 64 F) msg:
state_frame t=state_frame s ->forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch.
Proof.
intros E watch (bs & tx & f & i & X & b & n & Low & Rt & O & High & Cell & Clear).
exists bs,tx,f,i,X,b,n;refine(conj Low(conj(preserve_reservations_frame s t bs tx msg f i E X Rt)
(conj O(conj High(conj Cell _))))).
intros hp ws item W;apply(Clear hp ws item).
exact(cache_transfer t s hp ws item (eq_sym(f_equal (@memory_globals _) E))
(eq_sym(f_equal (@memaddrs 64 _) E))(eq_sym(f_equal (@be 64 _) E))W).
Qed.

(* An arbitrary reservation may come from a different choice of fence
   and first. The global handles still identify the same bs and tx. *)
Lemma cache_word_move {F}(s t:state 64 F)bs tx msg fence first ws item next:
(exists Y,runtime_tables_owning s bs tx msg fence first Y) ->
live_cache s ws item ->live_cache t ws next ->
preserves_reservations s t bs tx msg fence first ->
(forall hp,heap_ptr_at s hp ->forall b len,
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
apart_from(watched_region b len)item ->apart_from(watched_region b len)next) ->
forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch.
Proof.
intros (Y & hp & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & B & T & _)
(old & Ptr & _ & _ & _ & C) (top & _ & _ & _ & _ & K & (_ & Sl) & _ & _ & V & Size & Str & Ready)
Move Next watch (bs0 & tx0 & f & i & X & b & n & Low & Rt & O & High & Cell & Clear).
destruct Rt as(h & os & fs & ws0 & P & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Rest).
rewrite B in Bs;injection Bs as <-;rewrite T in Ts;injection Ts as <-.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(R:runtime_tables_owning s bs tx msg fence first X).
{ exists hp,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists bs,tx,fence,first,X,b,n;refine(conj Low(conj(Move X R)(conj O(conj High(conj Cell _))))).
intros stop w q (K' & (_ & Sl') & _ & _ & V' & Size' & Str' & Ready').
rewrite K in K';injection K' as <-.
assert(E:q=next).
{ refine(reusable_address_unique t stop top q next
(conj V'(conj Size'(conj Str'(fresh_contents_reusable _ _ _ _ _ _ Ready'))))
(conj V(conj Size(conj Str(fresh_contents_reusable _ _ _ _ _ _ Ready)))) _).
congruence. }
subst q.
destruct Rest as(_ & _ & _ & _ & _ & Fit).
destruct(Fit b n O)as(L & Len & End).
exact(Next hp H b n L Len End(Clear old ws item C)).
Qed.

Lemma cache_word_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item kb addr rv:
mapped s ->readable_block s bs addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first ->
forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch.
Proof.
intros M Ready K Run (Live & _ & _ & h & o & f & w & Lay & _) Post.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(RM:runtime_tables_owning s bs tx msg fence first base)by(exists h,o,f,w;exact Lay).
refine(cache_word_move s t bs tx msg fence first ws item item (ex_intro _ base RM) Live
(proj1 Post) _ (fun _ _ _ _ _ _ _ A=>A)).
intros X Rx.
set(O:=fun b len=>base b len \/X b len).
pose proof(join_reservations s bs tx msg fence first base X RM Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(readable_storage_mark_owned s t bs tx msg fence first addr rv O M Ready K Run Tables BsR TxR MsgR)).
Qed.
End Qz2ecc.

Module Qz2ecd.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qzc42 Qz1f06 Qz210c Qz2110 Qz20fb Qz210f Qz210b Qz210e Qz257 Qz2e83 Qz45f Qz45e Qz200 Qz26 Qz428 Qz1e Qz2ef Qz7ca Qz7cd Qzc75 Qz13ec Qz1d0 Qz130e Qza0 Qz12e4 Qzc8c Qz1e3 Qzf Qz819 Qza12 Qz15 Qz13ed Qz1675 Qz1da0 Qz1a0 Qzaf Qz9b Qzc46.
Import Qz2e85.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The caller may be an ordinary transaction. Recover the workspace from the
   dispatch prefix and reuse the checked suffix footprint and trie export. *)
Theorem dispatch_trie_tail input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz15.entry_call start main sys ->reached main sys trie_suffix s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->witness_storage_cache s hp ws item ->
evaluate(trie_suffix,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists h,heap_ptr_at t h /\witness_storage_cache t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(returning_marked_heap_floor trie_suffix s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;split;[exact Ptr|].
refine(witness_cache_segment_frame s t hp top ws item C Grow Dom Byte
(run_keeps_key _ _ (proj1 ProofBatch0093.Qz210f.ws_frame)(trie_suffix,s)Code(proj2 ProofBatch0093.Qz210f.ws_frame)_ _ Run) _).
intros b n a Region Cell.
destruct Work as(Floor & _ & _ & nib & K & Low).
pose proof(dispatch_nibble_origin input ctxt s0 k sys trie_suffix s D Sys At)as Eq.
destruct C as(_ & _ & _ & End & Ready).
assert(Range:w2n ws<=w2n a /\w2n a+8<=w2n hp).
{ unfold contained_word in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(instance_span s hp item _ _ Ready (or_introl(conj eq_refl eq_refl))));lia.
- destruct(instance_span s hp item b n Ready Seg);lia. }
exact(trie_older_word start s t ret nib hp a lower M (declaration_base _ _ _ D) Root U P H Limit
(eq_trans Eq K) ltac:(lia) ltac:(lia) (proj2 Range) Run Time).
Qed.

Theorem dispatch_trie_reader input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item (owns:word 64->N->Prop) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz15.entry_call start main sys ->reached main sys cache_reader_body s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->witness_storage_cache s hp ws item ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
published_witness_forest s ws lo hi ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->
apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(cache_reader_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\apart_from owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(trie_route s t ret (proj1 Ms) Run)as(x & z & v & Read & Frame & Get & Cases).
assert(H:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Frame;exact(proj1 A)).
destruct(dispatch_root_cache input ctxt s0 k sys x z lower hp hp ws item v D Sys
(reached_trans _ _ _ _ _ _ At Read) U P H (conj(N.le_refl _)(proj1(proj2 O))) Work (witness_cache_frame_eq s x hp ws item Frame WC) Get
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Read Run Get)))as(h & Hz & Bz & Cz & _).
destruct Cases as[Done|(e & y & u & last & out & Into & Entry & Call & Site & Next & Body & Exit)].
- exists h,item;split;[change(heap_ptr_at(state_frame t)h);rewrite Done;exact Hz|exact(conj(witness_cache_frame_eq z t h ws item Done Cz)Sep)].
- assert(Ae:guest_arenas e).
{ refine(paired_source_arena cache_entry_mark start e cache_body lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M (declaration_base _ _ _ D) U P _ (reached_trans _ _ _ _ _ _ Root Into) _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (trie_child_clock _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_ & _ & _ & Weak & Ready).
pose proof(proj2(instance_span s hp item _ _ Ready (or_introl(conj eq_refl eq_refl))));lia. }
assert(He:heap_ptr_at e h)by(change(heap_ptr_at(state_frame e)h);rewrite Entry;exact Hz).
destruct(published_trie_export s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest (proj1 Work)
Nib Room Default Hash Lo Hi W EL EH Into Ae (ex_intro _ h(conj He(conj(proj1 Bz)(witness_cache_frame_eq z e h ws item Entry Cz))))
Sep Bounds Call)as(top & next & Hy & Grow & Cy & Away & _).
assert(Hu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Next;exact Hy).
destruct(dispatch_trie_tail input ctxt s0 k sys u last lower top ws next ret D Sys (reached_trans _ _ _ _ _ _ At Site) U P Work Hu (proj2 Grow)(witness_cache_frame_eq y u top ws next Next Cy) Body
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Site Run Body)))as(fin & Hf & Cf).
exists fin,next;split;[change(heap_ptr_at(state_frame t)fin);rewrite Exit;exact Hf|exact(conj(witness_cache_frame_eq last t fin ws next Exit Cf)Away)].
Qed.

Theorem dispatch_after_mark_cache input ctxt s0 k sys s t lower hp ws item (owns:word 64->N->Prop) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
reached Qz15.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->witness_storage_cache s hp ws item ->
reader_ready s ws ->apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\apart_from owns next /\
(forall base len a,owns base len ->contained_word base len a ->
w2n sponge_frontier<=w2n a ->
(forall nib,FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n a) ->
memory t a=memory s a).
Proof.
intros D start main Sys At U P Work H WC ((h & fp & sp & A & O) & Layout & lo & hi & empty & code_hash & Forest & Default & Hash & Lo & Hi & EL & EH) Sep Bounds Run Time.
unfold heap_ptr_at in H.
assert(Same:h=hp)by(unfold arena_pointers in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_ & _ & _ & nib & K & Room).
pose proof(dispatch_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At)as Eq.
destruct(returning_local_binding _ _ _ _ _ s t ret Run)as(b & ls & rt & v & z & last & En & Get & Edge & Tail & Exit).
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & L & _);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in *.
assert(Path:reached after_storage_mark s cache_reader_body e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:published_witness_forest e ws lo hi).
{ apply(published_witness_forest_frame s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(dispatch_trie_reader input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys
(reached_trans _ _ _ _ _ _ At Path) U P Work (witness_cache_frame_eq s e hp ws item eq_refl WC) A O Layout Fe
(eq_trans Eq K) Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top & next & Ptr & Ready & Away).
assert(Frame:state_frame t=state_frame z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;reflexivity. }
exists top,next;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Ptr|split;[exact(witness_cache_frame_eq z t top ws next Frame Ready)|split;[exact Away|]]].
intros base len a Own Cell Floor Low.
rewrite(f_equal (@memory 64 _) Frame:memory t=memory z).
assert(End:lower<=clock(snd(evaluate(after_storage_mark,s))))by(rewrite Run;exact Time).
refine(dispatch_storage_word input ctxt s0 k sys s e z v nib hp a lower owns D Sys At U P H
(proj1(proj2 O)) (eq_trans Eq K) Floor (Low nib (eq_trans Eq K)) _
(dispatch_cache_owned input ctxt s0 k sys s hp ws item lower owns D Sys At U P H (proj1(proj2 O)) Work WC Sep End)
Path Get End).
exists base,len;exact(conj Own(conj Cell(Bounds base len Own))).
Qed.
End Qz2ecd.

Module Qz2ece.
Import Qz2ecc Qz2e9e Qz2e86 Qz1a70 Qzd80.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz1cde Qz1cd5 Qz1f55 Qz1ab8 Qz1aaa Qz2110 Qz309 Qz257 Qz2e83 Qz45f Qz1a9f Qz200 Qz26 Qz465 Qz1210 Qz1e Qze13 Qz2ef Qz7ca Qz13ec Qz30f Qz1d0 Qz130e Qz2e9c Qz2ecd Qzc8c Qz1e3 Qzdff Qzf Qz819 Qza12 Qz15 Qza01 Qz1a0.
Import Qz2e75 Qz1cdf Qz20f7 Qz1f5c Qzc42 Qz12c Qz150a Qzc46.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition read_segments bs tx msg (tables:list table_instance) (b:word 64)(len:N):=
(b=bs /\len=80) \/ (b=tx /\len=72) \/ (b=msg /\len=176) \/
exists r,List.In r tables /\instance_segments r b len.

Definition resume_segments bs tx msg kb tables b len:=
read_segments bs tx msg tables b len \/ (b=block_key_address bs /\len=64) \/ (b=kb /\len=32).

Theorem dispatch_resume_prefix input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=resume_segments bs tx msg kb tables in
reached Qz15.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->storage_key_order bs tx ->
live_cache s ws item ->cache_key_apart ws item bs ->
(forall b len,cache_regions ws item b len ->segment_apart b len kb 32) ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->apart_from(cache_regions ws item)r) ->
reader_ready s ws ->cache_record_gaps bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall watch,cache_packet_word s msg watch ->cache_packet_word t msg watch) /\
exists next,cache_record_gaps bs tx msg next /\
(cache_placed s ws bs ->cache_placed t ws bs) /\
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start tables X Sys At U P Work Low Order (h & Ptr & _ & _ & Min & WC) Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & _ & _ & _ & _ & _ & Group & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(dispatch_nibble_origin input ctxt s0 fuel sys after_storage_mark s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(ReadFit:forall b len,read_segments bs tx msg tables b len ->
w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]];try solve[lia].
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Fit:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Order;intros b len [I|[(-> & ->)|(-> & ->)]];[specialize(ReadFit b len I)| |];lia. }
assert(Clear:apart_from X item).
{ intros b len c k [I|[(-> & ->)|(-> & ->)]] Seg.
- destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & In & Part)]]].
+ destruct(proj1(Loc c k Seg));destruct Order;unfold segment_apart;lia.
+ exact(proj1(proj2(Loc c k Seg))).
+ exact(proj2(proj2(Loc c k Seg))).
+ destruct(Sep r In c k b len (or_intror Seg) Part);[right|left];assumption.
- destruct(Key c k(or_intror Seg));[right|left];assumption.
- destruct(Kb c k(or_intror Seg));[right|left];assumption. }
pose proof WC as(_ & (_ & Slot) & _ & Span0 & Ready0).
pose proof(proj2(instance_span s hp item (table_address item)88 Ready0 (or_introl(conj eq_refl eq_refl))))as Space0.
assert(Lo:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
set(hold:=fun b len=>X b len \/ (b=ws /\len=w2n(table_address item)-w2n ws) \/
(b=bs /\len=w2n(block_key_address bs)+64-w2n bs)).
assert(Hold:apart_from hold item).
{ intros b len c width [Own|[(-> & ->)|(-> & ->)]] Seg.
- exact(Clear b len c width Own Seg).
- left;pose proof(instance_segment_after_header s hp item Ready0 c width Seg);lia.
- destruct(proj1(Loc c width Seg));destruct Order;unfold segment_apart;lia. }
assert(Range0:forall b len,hold b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Own|[(-> & ->)|(-> & ->)]];[exact(Fit b len Own)|lia|destruct Order;lia]. }
set(protected:=fun b len=>88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\apart_from(watched_region b len)item).
assert(Extend:forall b len,hold b len ->protected b len).
{ intros b len I;destruct(Range0 b len I)as(L & W & E);refine(conj L(conj W(conj E _))).
intros u m c k (-> & ->) Seg;exact(Hold b len c k I Seg). }
destruct(dispatch_after_mark_cache input ctxt s0 fuel sys s t lower hp ws item protected ret D Sys At U P Work H WC Reader
(fun b len c k I=>proj2(proj2(proj2 I)) b len c k (conj eq_refl eq_refl))
(fun b len I=>conj(proj1 I)(conj(proj1(proj2 I))(proj1(proj2(proj2 I))))) Run Time)
as(stop & next & Top & Ready & AllSep & AllKeep).
pose proof(fun b len c k I=>AllSep b len c k(Extend b len I))as Protected.
pose proof(fun b len a I=>AllKeep b len a(Extend b len I))as Keep.
assert(Away:apart_from X next)by(intros b len c k I;exact(Protected b len c k(or_introl I))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold heap_ptr_at in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qz1ab8.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names (strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold heap_ptr_at in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(LayoutKeep:forall a,lookup_layout_cell bs tx msg tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,read_segments bs tx msg tables b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(ReadFit b len I).
refine(Keep b len a(or_introl(or_introl I))Cell _ _);unfold contained_word in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
intros a [C|[C|[C|(r & b & len & I & Sg & C)]]].
- apply(Frame bs 80 a);[left;auto|exact C].
- apply(Frame tx 72 a);[right;left;auto|exact C].
- apply(Frame msg 176 a);[right;right;left;auto|exact C].
- apply(Frame b len a);[do 3 right;exists r;auto|exact C].
}
split.
{ refine(cache_word_move s t bs tx msg fence first ws item next _
(ex_intro _ hp(conj H(conj Align(conj Limit(conj Min WC)))))
(ex_intro _ stop(conj Top(conj Al(conj(proj2 Span)(conj Min Ready)))))
(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay Top Al Span Bs Ts Dom Byte LayoutKeep) _).
- exists (message_table_regions bs pl rows n bo arr tx log builder fence first),hp,old,fresh,warm;exact Lay.
- intros h0 P0 b len L Width End Disj c k d size (-> & ->) Seg.
unfold heap_ptr_at in P0;rewrite H in P0;injection P0 as <-.
exact(AllSep b len d size (conj L(conj Width(conj End Disj))) Seg). }
exists next;split.
- intros c k Sg;split.
+ pose proof(Protected bs (w2n(block_key_address bs)+64-w2n bs)c k (or_intror(or_intror(conj eq_refl eq_refl))) Sg)as Zone.
unfold segment_apart in Zone;destruct Order;lia.
+ split.
* apply(Away tx 72 c k);[left;right;left;auto|exact Sg].
* apply(Away msg 176 c k);[left;right;right;left;auto|exact Sg].
- split.
1:{ intros(lo & hi & Minimum & Placed).
exists lo,hi;split;[exact Minimum|].
apply(cache_bounded_frame s t ws bs lo hi _ Placed Slot Span0).
intros a L U0.
refine(Keep ws (w2n(table_address item)-w2n ws) a (or_intror(or_introl(conj eq_refl eq_refl))) _ _ _).
- unfold contained_word;lia.
- lia.
- intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
split;[exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))|].
split.
+ intros b len [Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) Sg);[right|left];assumption.
+ split.
* intros b len [Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) Sg);[right|left];assumption.
* exists stop,old,fresh,warm;split.
-- apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte).
exact LayoutKeep.
-- intros r I c k b len [Ws|Sg] Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
assert(Z:X b len)by(left;do 3 right;exists r;auto).
destruct(Away b len c k Z Sg);[right|left];assumption.
Qed.

Theorem dispatch_resume_layout input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=resume_segments bs tx msg kb tables in
reached Qz15.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n msg ->storage_key_order bs tx ->
live_cache s ws item ->cache_key_apart ws item bs ->
(forall b len,cache_regions ws item b len ->segment_apart b len kb 32) ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->apart_from(cache_regions ws item)r) ->
reader_ready s ws ->cache_record_gaps bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
store_read_layout start t msg false.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
destruct(dispatch_resume_prefix input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_ & next & Gaps & _ & Cache).
exists ws,next,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj _ (conj Cache Order)))).
intros b len c k (-> & ->) Seg;exact(proj2(proj2(Gaps c k Seg))).
Qed.
End Qz2ece.

Module Qz2ecf.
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
Import Qz1f0e Qz1cdf Qz22ad Qz20f8 Qz22b9 Qz214e Qz2155 Qz1f3e Qz10bb Qz12c Qzd Qzb Qz200 Qz136 Qz1f41 Qzf33 Qz1e Qze13 Qz19b9 Qz1abf Qz1ac1 Qz2ef Qz13ec Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qz2e9b Qz2e9c Qz2e86 Qzf Qza12 Qz1029 Qza01 Qz84f Qz118b Qz9b.
Import Qz2eca Qz2e7b Qz1f5c Qz2118 Qz1e3 Qz819 Qz1f55 Qzc75 Qz2ecb Qz2ece Qza14 Qz26 Qz7ca Qz15.
Import Qz24aa Qz24ab.
Import Qz2e75.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem store_original_layout {F}(h x:state 64 F) bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt:
mapped h ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed h ws bs ->w2n kb+128<=w2n ws ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz1d0.entry_call x(strlit "get_storage_original")args p ls rt ->
p=function_body guestFn_get_storage_original /\
let c:=set_locals ls(dec_clock x)in
cache_placed c ws bs /\cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
readable_block c bs target /\has_word c(strlit "addr")target.
Proof.
intros M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW At Here En.
destruct(receipt_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 KB Order All Cache x site args At Here)
as(Slab & Cx & Keys & Shape & _).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
split;[reflexivity|].
split.
{ refine(cache_placed_slab h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros ptr L H;exact(Slab ptr ltac:(lia) H). }
split;[exact(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)|].
exact(conj(readable_block_frame x c bs target eq_refl (Keys target Key)) Addr).
Qed.

Definition store_read_seed {F}(start h:state 64 F)msg:=
exists bs pl rows n bo arr tx log builder fence first ev kb a b ws cache cm target,
w2n ws<=w2n bs /\witness_cache_after_workspaces start ws /\
cache_record_gaps bs tx msg cache /\
cache_placed h ws bs /\w2n kb+128<=w2n ws /\
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b /\
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\frame_record ev /\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\88<=w2n kb /\
storage_key_order bs tx /\
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) /\
target_slot_safe ev cm kb /\
gas_cell h ev 112=Word cm /\gas_cell h cm 32=Word target /\readable_block h bs target /\
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first.

Lemma current_layout_frame {F}(start s t:state 64 F)msg:
state_frame t=state_frame s ->store_read_layout start s msg false ->store_read_layout start t msg false.
Proof.
intros E (ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & W & L & A & C & O).
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj W(conj L(conj A(conj(cache_frame_eq s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C) O)))).
Qed.

Theorem store_read_sites input ctxt s0 k lower sys h msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
mapped h ->store_read_seed start h msg ->
forall site x args p ls rt f,lreach(function_body guestFn_op_sstore)h site x ->
calls_here site f args ->Qz1d0.entry_call x f args p ls rt ->
(f=strlit "get_storage_original" ->store_read_layout start(set_locals ls(dec_clock x))msg true) /\
(f=strlit "get_storage" ->store_read_layout start(set_locals ls(dec_clock x))msg false).
Proof.
intros D start Sys VisitH U P Cut M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ev & kb & a & b & ws & cache & cm & target &
WS & Work & Loc & Placed & PW & Links & Ev & Fr & Kb & K88 & Order & All & Safe & Ptr & Cell & Key & Cache)
site x args p ls rt f At Here En.
assert(Lo:w2n bs+80<=w2n msg).
{ pose proof(proj1 Links)as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _);lia. }
assert(Low:w2n ws<=w2n msg)by lia.
assert(Sep:apart_from(recipient_region msg)cache).
{ intros c len d size (-> & ->) Seg;exact(proj2(proj2(Loc d size Seg))). }
assert(Old:forall u site0 args0 body ol ort,
lreach(function_body guestFn_op_sstore)h site0 u ->calls_here site0(strlit "get_storage_original")args0 ->
Qz1d0.entry_call u(strlit "get_storage_original")args0 body ol ort ->
body=function_body guestFn_get_storage_original /\
let c:=set_locals ol(dec_clock u)in
cache_placed c ws bs /\cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
readable_block c bs target /\has_word c(strlit "addr")target).
{ intros u site0 args0 body ol ort;exact(store_original_layout h u bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site0 args0 body ol ort M Links Ev Fr Kb K88 ltac:(lia) Order All Safe Ptr Cell Key Cache Placed PW). }
split;intro Eq;subst f.
- destruct(Old _ _ _ _ _ _ At Here En)as(_ & _ & C & K & Addr).
exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj Sep(conj C _)))).
exists target;exact(conj K Addr).
- destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & z & Visit & Called & Enter & Read & E).
refine(current_layout_frame start z (set_locals ls(dec_clock x)) msg ltac:(rewrite E;reflexivity) _).
destruct(Old _ _ _ _ _ _ Visit Called Enter)as(-> & Pc & C & K & Addr).
set(c:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Hit.
destruct(original_read_split _ h c z target value Hit (path_code _ _ (proj1 M) _ _ Hit) Addr Read)
as[Frame|(mark & marked & before & done_ & val & AtMark & Entry & A & Write & Next & B & AtWitness & Run & Exit)].
+ exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj Work(conj Low(conj Sep(conj(cache_frame_eq c z ws cache kb bs pl rows n bo arr tx log builder msg fence first Frame C) Order)))).
+ refine(current_layout_frame start done_ z msg Exit _).
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb target val
(cache_frame_eq c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry C)
(readable_block_frame c mark bs target Entry K) (path_mapped _ _ _ _ M AtMark) A Write)as Ck.
destruct(cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)
as(Live & Gap & KB & hp & o & f & w & Lay & Apart).
pose proof(reached_trans _ _ _ _ _ _ VisitH AtWitness)as Path.
pose proof(reached_return_time _ _ _ _ Path)as Time;rewrite Run in Time.
destruct(original_mark_forest c mark marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first target val
C Pc (path_mapped _ _ _ _ M AtMark) Entry A Write Next
(cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck))
as(lo & hi & Minimum & Bound & Forest).
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ (N.le_trans _ _ _ Cut Time)(evaluate_clock _ _ _ _ Run)).
pose proof(dispatch_reader_ready input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
exact(dispatch_resume_layout input ctxt s0 k sys before done_ lower ws cache kb bs pl rows n bo arr tx log builder msg fence first
hp o f w value D Sys Path U P Work Low Order Live Gap KB Lay Apart Ready Loc WS K88
ltac:(lia) Run (N.le_trans _ _ _ Cut Time)).
Qed.

Definition store_handler_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec msg:=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
store_read_seed start h msg /\
forall site args x body ls rt v z,
lreach (function_body guestFn_op_sstore)h site x ->calls_here site(strlit "set_storage")args ->qbb s ev rec x ->
Qz1d0.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
receipt_write_layout(set_locals ls(dec_clock x))msg.

Theorem handler_table_duties input ctxt s0 k lower s ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
mapped s ->store_handler_duties start lower s ev rec msg ->store_table_duties start lower s ev rec msg.
Proof.
intros D start Sys U P Cut M Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame)as(Seed & Write).
destruct(store_read_sites input ctxt s0 k lower s h msg D Sys At U P Cut (path_mapped _ _ _ _ M At) Seed site x args body ls rt f Lex Here En)
as(Old & Current).
refine(conj Old(conj Current _)).
intro E;subst f;exact(Write site args x body ls rt v z Lex Here Q En Run Time).
Qed.
End Qz2ecf.

Module Qz2ed0.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import Qz1518 Qzd6e Qz257 Qz45f Qz200 Qz342 Qz26 Qz5d6 Qz5d4 Qz1719 Qzd6c Qzd02 Qz9b0 Qz1bc2 Qz2e8c Qz1e Qz9fa Qz1dd Qz1d0 Qzd81 Qzf Qz15 Qza01 Qz84f Qz1bc1 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Theorem dispatch_journal_bounds input ctxt s0 k s bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n heap_limit ->
exists log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
w2n(block_key_address bs)+64<=w2n log /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz26.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block & B & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From))in Bs;rewrite B in Bs;injection Bs as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D) Visit)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:pointer_property(above_floor(w2n log+journal_bytes))st).
{ exists stop;split;[exact Pt|unfold above_floor;lia]. }
destruct(tx_floor_in_attempt st _ Cs Floor (initialized_attempt_tx_zero input ctxt s0 k st D Visit) _ _ From)as(w & W & Bound).
rewrite Ts in W;injection W as <-.
assert(Keep:forall key,fixed_journal_global key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ Cs Stable From)). }
destruct journal_globals_fixed as[J0 Cap0].
exists log;rewrite(Keep _ J0),(Keep _ Cap0).
refine(conj J(conj Cap(conj Pre(conj _ _)))).
- pose proof(block_key_above_record _ Limit);lia.
- destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.

Definition transient_table (s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
exists bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).

Theorem transient_table_bounds input ctxt s0 k s ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
transient_table s ev rec ->transient_journal s ev rec.
Proof.
intros D start Site (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & J).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(dispatch_journal_bounds input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))
as(l & H & Cap & _ & Before & After).
rewrite J in H;injection H as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
End Qz2ed0.

Module Qz2ed1.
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
Import Qz1cd0 Qz228a Qz22cc Qz2147 Qz1a70 Qz2359 Qz1d89 Qz10bb Qzd Qz45e Qz1a9c Qz1eda Qzd6c Qz11a8 Qz7ca Qz30f Qz1d0 Qz1170 Qz2ebd Qz1e3 Qz1029 Qz15.
Import Qzd77 Qz2162 Qz24a0 Qz1f2f Qz1d8a Qz1f2b Qze13 Qzd5 Qz2ebe Qza01 Qz9b.
Import Qz2180 Qz214d Qz2165 Qz2150 Qz2151 Qz37d Qz136 Qz1c45 Qz1e Qz2ebf Qzf Qz84f Qza0 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition tracked_setter {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin :=
guarded_input x bs pl rows n bo arr tx log builder msg fence first kb (snd origin) /\
setter_mode x bs tx msg fence first origin.

Theorem setter_prefix {F}(h t:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first kb origin lower
r site0 x0 args0:
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=scratchStart ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->I x0.
Proof.
intros I M Ev Fr Kb Low Fit Room Order Gap After All Writers Init Run Time At Here.
refine(sstore_write_flow h t ev I r lower site0 x0 args0 M Ev Fr _ _ _ Init Run Time At Here).
- intros x y E ((Ix & prior & address & lo & items & OK & Rows) & Q).
split.
+ split;[exact(read_indexes_state_frame x y bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(destruct Order;lia) After E Rows).
+ exact(setter_mode_keep x y bs tx msg fence first origin (preserve_reservations_frame x y bs tx msg fence first E) Q).
- intros x y _ (G & D & B & W) (Rows & Q).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb origin x y
Low Fit Order Gap After G D B (or_introl W) Rows Q).
- intros site f args x body ls rt v z [Prefix|Other] Lex Call Pre En Body End.
2:{ exact(Writers site f args x body ls rt v z Other Lex Call Pre En Body End). }
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active Lex))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args body ls rt v M Kb Room ltac:(pose proof(w2n_lt log);lia)
Lex Call Prefix En Body Ex (All site x Lex))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb origin x z
Low Fit Order Gap After Gl D B _ (proj1 Pre)(proj2 Pre)).
destruct Eff as[S|W];[left|now right].
intros a EndA;apply S;intro Bad;pose proof(stack_cells_high ev a Fr Bad);lia.
Qed.
End Qz2ed1.

Module Qz2ed2.
Import Qz2ebf Qz1a9c Qz1d89.
Import Qz1a70.
Import Qz1f41 Qz2e9b Qz2e7f.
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
Import Qz1ae5 Qz1f0e Qz1cdf Qz1f5c Qz2118 Qz24aa Qz2448 Qz1f55 Qz12c Qzd Qz2e78 Qz2e79 Qz200 Qzd9f Qz1bc4 Qz11a8 Qz1f41 Qzf38 Qz19b9 Qz2ec8 Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qz2ecf Qz2e9b Qz1e3 Qzf Qz1029 Qz15 Qz118b.
Import Qz2e75 Qz2ebd Qz22cc Qz22ad Qz45e Qzd6c Qz1e Qz136 Qz9b Qz2ef.
Import Qz1eda Qz7ca Qz2ebe Qz22bc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition store_cache_head {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first.

Theorem dispatch_store_seed input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
reached frame_dispatch_call s (function_body guestFn_op_sstore) h ->state_frame h=state_frame s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->readable_target bs tx msg fence first s ev ->
store_cache_head s bs pl rows n bo arr tx log builder msg fence first ->
store_read_seed start h msg /\
exists kb cm target,frame_record ev /\FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\w2n kb+32<=scratchStart /\
target_slot_safe ev cm kb /\gas_cell h ev 112=Word cm /\gas_cell h cm 32=Word target /\
readable_key bs tx msg fence first h target.
Proof.
intros D start Site At E Ev (child & rec & a & b & Fr & Lo & Gap & Stack & L)
(bs0 & tx0 & B & T & Code & Reads) Target Head.
pose proof(proj1 Stack)as Ch;unfold active_child in Ev,Ch;rewrite Ev in Ch;injection Ch as <-.
pose proof(proj1 L)as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
assert(Ix:lookup_indexes s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Reads)).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Low & _ & BL & Kb & Fit).
rewrite Bs in BL;injection BL as <-.
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Kb)
as(Order & ws & cache & WS & Work & PW & Loc & Placed & Cache & _).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm & target & Ptr & Cell & Safe & Key).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St & Lh).
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Mem:memory h=memory s)by exact(f_equal (@memory _ _) E).
split.
2:{ exists kb,cm,target.
refine(conj Fr(conj(proj1 St) _)).
split;[rewrite G;exact Kb|].
split;[change(w2n heap_limit)with scratchStart in Max;lia|].
split;[exact Safe|].
destruct(readable_target_frame bs tx msg fence first s h ev E Target)
as(p & value & P & C & KeyAt & _).
unfold gas_cell in P,C;rewrite Mem in P,C;unfold gas_cell in Ptr,Cell.
rewrite Ptr in P;injection P as <-;rewrite Cell in C;injection C as <-.
unfold gas_cell;rewrite Mem;exact(conj Ptr(conj Cell KeyAt)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ev,kb,a,b,ws,cache,cm,target.
refine(conj WS(conj Work(conj Loc(conj(cache_placed_eq s h ws bs E Placed)(conj PW(conj Lh(conj(proj1 St)(conj Fr _)))))))).
split;[rewrite G;exact Kb|].
change(2701131776<=w2n kb)in Low.
assert(K88:88<=w2n kb)by lia.
refine(conj K88(conj Order _)).
split.
- intros q u Lex.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex))as Visit.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site Visit)as(other & Bo & Sk).
assert(C:code s=guest_table)by exact(path_code Qz15.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Site).
rewrite(dispatch_block_same s u _ C Visit),Bs in Bo;injection Bo as <-;exact Sk.
- split;[exact Safe|].
split;[unfold gas_cell;rewrite Mem;exact Ptr|].
split;[unfold gas_cell;rewrite Mem;exact Cell|].
exact(conj(readable_block_frame s h bs target E Key)(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)).
Qed.

Definition store_driver_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
store_cache_head s bs pl rows n bo arr tx log builder msg fence first /\

forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
forall site args x body ls rt v z,
lreach (function_body guestFn_op_sstore)h site x ->calls_here site(strlit "set_storage")args ->qbb s ev rec x ->
Qz1d0.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
(created_key h bs tx msg fence first target ->created_key x bs tx msg fence first target) /\
guarded_input x bs pl rows n bo arr tx log builder msg fence first kb Gd /\
preserves_reservations h x bs tx msg fence first.

Definition joint_store_duties {F}(start:state 64 F) lower (s:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
forall h,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->state_frame h=state_frame s ->
store_read_seed start h msg /\
forall site args x body ls rt v z,
lreach (function_body guestFn_op_sstore)h site x ->calls_here site(strlit "set_storage")args ->qbb s ev rec x ->
Qz1d0.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
receipt_write_layout(set_locals ls(dec_clock x))msg /\
(forall watch,(forall kb,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
preserves_reservations s (set_locals ls(dec_clock x)) bs tx msg fence first ->
forall prior address lo items,Gd address items ->
floored_rows x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
setter_region (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb watch) ->
receipt_write_packet_layout(set_locals ls(dec_clock x))msg watch).

Lemma ordinary_store_duties {F}(start:state 64 F) lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
joint_store_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->
store_handler_duties start lower s ev rec msg.
Proof.
intros Both h At E;destruct(Both h At E)as(Read & Write).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
exact(proj1(Write site args x body ls rt v z Lex Here Q En Run Time)).
Qed.

Theorem dispatch_store_duties input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->readable_target bs tx msg fence first s ev ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
mapped s ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
store_driver_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->
joint_store_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target U P M Low B L (Seed & Write) h At Frame.
destruct(dispatch_store_seed input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At Frame Ev Warm Core Target Seed)as(Read & kb & cm & target & Fr & Name & Kb & Fit & Safe & Ptr & Cell & Query).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
destruct(Write h At Frame site args x body ls rt v z Lex Here Q En Run Time kb cm target Kb Ptr Cell)as(Carry & (Indexes & prior & address & lo & items & OK & Data) & Pass).
assert(Rows:setter_input x bs pl rows n bo arr tx log builder msg fence first kb).
{ split;[exact Indexes|exists prior,address,lo,items;exact Data]. }
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(proj1(located_write_entry h x ev cm target kb site args body ls rt Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En))as Body.
assert(Qx:separated_block_account_key bs target \/created_key x bs tx msg fence first target).
{ destruct Query as[Old|New];[now left|right;exact(Carry New)]. }
destruct(setter_at_call input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb
D (Qz1e3.reached_trans _ _ _ _ _ _ Site At) U P Low B L Lex Here En Body Qx Rows)as(Mode & Ready).
destruct(receipt_write_entry h x ev cm target kb site args body ls rt v z lower bs pl rows n bo arr tx log builder msg fence first
Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En Low B L Mode Run Time Ready)as(Ordinary & Packet).
split;[exact Ordinary|intros watch R;apply Packet;refine(R kb Kb _ prior address lo items OK Data)].
refine(preserve_reservations_trans s h _ bs tx msg fence first (preserve_reservations_frame s h _ _ _ _ _ Frame) _).
exact(preserve_reservations_trans h x _ bs tx msg fence first Pass (preserve_reservations_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ eq_refl)).
Qed.
End Qz2ed2.

Module Qz2ed3.
Import Qz2ebf.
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
Import Qz22cc Qz259e Qz20d4 Qz1a70 Qz84d Qz1a9c Qzd6c Qz281 Qz1211 Qz1210 Qz2ed1 Qzf Qz848 Qz1a0 Qz9b.
Import Qz21ff Qz96 Qzf0f Qz12c Qzd7b Qz89e Qz819 Qza12.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem setter_after_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb (origin:setter_origin F) stop prior address lo items hp old fresh warm:
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
heap_ptr_at t stop ->aligned 3 stop ->w2n stop<=w2n heap_limit ->
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n stop) ->
snd origin address items ->
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall a,log_row_cell bs tx msg log (items++(old++fresh)++warm)a ->memory t a=memory s a) ->
(tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin) /\
call_records s t tx msg /\
floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Proof.
intros After D B Names Bs Ts P Al Limit Grow
OK Rows Lay Frame.
pose proof(proj1 Lay)as H.
specialize(Grow hp H).
pose proof(emitter_rows_post s t stop bs pl rows n bo arr tx prior log kb address builder msg fence first lo hp old fresh warm items
Rows Lay After D B Names Bs Ts Frame P Al (conj Grow Limit))as Post.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a A;apply Frame;left.
destruct A as[X|[X|[X|(r & b & len & I & Sg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
2:{ split;[|exact Post].
pose proof Post as(_ & (_ & _ & _ & _ & _ & Rt & _) & _).
pose proof Lay as(_ & _ & Max & _ & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & Group & _).
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first Rt D B _ _ _).
- unfold gas_cell;apply Keep;right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s hp hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst q.
apply Keep;do 3 right;exists r,b,len;auto. }
intros ((Ix & _) & Q).
split.
- split.
+ destruct Ix as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false
(Build_record_table 8 20 24 32) a Lay (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow D B Keep)as(As & Ar).
destruct(layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true
_ b Lay Bin ltac:(change(72+8<=80);lia) Sb Rb Grow D B Keep)as(Bs' & Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs'(conj Br Wb)))].
+ exists prior,address,lo,items;split;[exact OK|].
exact Post.
- exact(setter_mode_keep s t bs tx msg fence first origin
(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay P Al (conj Grow Limit) Bs Ts D B Keep) Q).
Qed.
End Qz2ed3.

Module Qz2ed4.
Import Qz2ebf.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz1cde Qz1cd5 Qz1f55 Qz1ab8 Qz1aaa Qz2110 Qz309 Qz257 Qz2e83 Qz45f Qz1a9f Qz200 Qz26 Qz465 Qz1210 Qz1e Qze13 Qz2ef Qz7ca Qz13ec Qz30f Qz1d0 Qz130e Qz2e9c Qz2ecd Qzc8c Qz1e3 Qzdff Qzf Qz819 Qza12 Qz15 Qza01 Qz1a0.
Import Qz2e75 Qz21cc.
Import Qz45e Qz20d4 Qz1a9c Qzd6c Qz281 Qz2ece Qz2ed3 Qz2ed1 Qz9b.
Import Qz21ff.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

(* Use the actual storage members, since an arbitrary extension could
   also list tables whose contents are changed by the witness lookup. *)
Definition separated_setter_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb item (Gd:row_guard) :=
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) /\
exists prior address lo inner,Gd address inner /\
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner /\
forall r,List.In r inner ->apart_from(instance_segments item)r.

Definition setter_read_segments bs tx msg log tables b len :=
read_segments bs tx msg tables b len \/ (b=log /\len=journal_bytes).

Theorem setter_after_mark input ctxt s0 fuel sys s t lower ws item kb (target:setter_origin HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
live_cache s ws item ->reader_ready s ws ->
(exists prior address lo inner hp old fresh warm,snd target address inner /\
floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner /\
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
apart_from(setter_read_segments bs tx msg log(inner++(old++fresh)++warm))item) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb target ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb target) /\
call_records s t tx msg /\
(forall next,live_cache t ws next ->
separated_setter_rows t bs pl rows n bo arr tx log builder msg fence first kb next (snd target)).
Proof.
intros D start Sys At U P Work WS Before After (h & Ptr & _ & _ & Min & WC) Reader
(prior & address & lo & inner & hp & old & fresh & warm & OK & Rows & Lay & Clear) Run Time.
set(tables:=inner++(old++fresh)++warm)in *.
set(X:=setter_read_segments bs tx msg log tables)in *.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(dispatch_nibble_origin input ctxt s0 fuel sys after_storage_mark s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(journal_bytes)with 16777216;change(journal_bytes)with 16777216 in After;lia. }
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n sponge_frontier)with 2701132496 in Sponge;lia. }
destruct(dispatch_after_mark_cache input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)
as(stop & next & Top & Ready & Away & Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold heap_ptr_at in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qz1ab8.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names (strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold heap_ptr_at in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold storage_witness_keys;cbn[List.In];tauto. }
assert(Cells:forall a,log_row_cell bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold contained_word in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
intros a [[C|[C|[C|(r & b & len & I & Sg & C)]]]|C].
+ apply(Frame bs 80 a);[left;left;auto|exact C].
+ apply(Frame tx 72 a);[left;right;left;auto|exact C].
+ apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+ apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+ apply(Frame log journal_bytes a);[right;auto|exact C].
}
destruct(setter_after_read s t bs pl rows n bo arr tx log builder msg fence first kb target stop
prior address lo inner hp old fresh warm After Dom Byte Counters Bs Ts Top Al (proj2 Span)
ltac:(intros h0 P0;unfold heap_ptr_at in P0;rewrite H in P0;injection P0 as <-;exact(proj1 Span))
OK Rows Lay Cells)as(Post & Records & RowsT).
split;[exact Post|split;[exact Records|]].
intros q Live.
assert(LiveNext:live_cache t ws next)by(exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))).
pose proof(proj2(live_cache_unique t ws next ws q LiveNext Live))as ->.
split.
- intros b len Seg;exact(Away log journal_bytes b len (or_intror(conj eq_refl eq_refl)) Seg).
- exists prior,address,lo,inner;split;[exact OK|split;[exact RowsT|]].
intros r I c k b len Seg Part.
assert(Own:X b len).
{ left;do 3 right;exists r;split;[apply in_or_app;now left|exact Part]. }
destruct(Away b len c k Own Seg);[right|left];assumption.
Qed.
End Qz2ed4.

Module Qz2ed5.
Import Qz2ebf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1f0e Qz1cdf Qz1f2f Qz1d8a Qz24ad Qz214d Qz22b9 Qz2150 Qz2151 Qz1d89 Qz1f2b Qz1f34 Qzd Qz258 Qzf2b Qz1727 Qz1a9c Qz136 Qz169f Qzd6c Qz12f2 Qzf33 Qz1e Qze13 Qz2ef Qz30f Qza0 Qz2ed4 Qz2e7b Qzf Qz1029 Qza01 Qz84f Qz9b.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem rows_before_original {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache (Gd:row_guard):
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
separated_setter_rows h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->
forall x site args ls,lreach opcode h site x ->calls_here site(strlit "get_storage_original")args ->
separated_setter_rows (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb cache Gd.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After (Log & prior & address & lo & items & OK & Rows & Sep) x site args ls Lex Here.
split;[exact Log|exists prior,address,lo,items;split;[exact OK|split;[|exact Sep]]].
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
floored_rows u bs pl rows n bo arr tx prior log kb address builder msg fence first lo items).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z E (Name & R);split.
- rewrite(f_equal (@globals 64 _) E:globals z=globals u);exact Name.
- exact(rows_frame_step u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E R). }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(Whole:lexical_frame_calls opcode h P original_calls).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(E & Ru).
apply(Move z (state_frame z) eq_refl).
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(prefix_effect h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Prefix En Run E (All q u Visit))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[now rewrite G|].
destruct Eff as[S|[Early|Key]].
+ refine(operand_rows u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before After (conj G(conj D(conj B _))) Ru).
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);change scratchStart with (w2n heap_limit) in H;lia.
+ exact(evm_buffer_rows u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia) Before After G D B Early Ru).
+ exact(key_buffer_rows u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
(proj1 Order) Gap After G D B Key Ru).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) u q argv Visit Call)as(_ & Cu & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls0(dec_clock u))in *.
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ ProofBatch0096.Qz22b9.warm_ev en z _ (proj1 Mu) Run)E)|].
destruct(proj1(readable_storage_warm_trace en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Run))
as(e & t & top & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & Exit).
pose proof(key_buffer_rows u e bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
(proj1 Order) Gap After G D B W Ru)as Re.
exact(rows_frame_step t z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After Exit
(warm_query_rows e t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items d top (block_key_address bs) (n2w 1) rv
Me After Re (or_intror Slot) Tr H (or_intror Q) T K V Body)). }
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl (conj Ev Rows)) Whole Lex Here)as(End & _).
exact(proj2(Move (state_frame x) (set_locals ls(dec_clock x)) eq_refl End)).
Qed.
End Qz2ed5.

Module Qz2ed6.
Import Qz2ebf.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz1cd5 Qz1cdf Qz2110 Qz1a9c Qz200 Qzd6c Qze13 Qz7ca Qz13ec Qz1d0 Qz130e Qz2ed4 Qz2e75 Qz2ed1 Qzf Qz819 Qza12 Qz15.
Import Qz21ff.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem setter_after_mark_separated input ctxt s0 fuel sys s t lower ws item kb (target:setter_origin HostMemory.HostMemory) bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->reached frame_dispatch_call sys after_storage_mark s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_record_gaps bs tx msg item ->reader_ready s ws ->storage_key_order bs tx ->
separated_setter_rows s bs pl rows n bo arr tx log builder msg fence first kb item (snd target) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb target ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb target) /\
call_records s t tx msg /\
(forall next,live_cache t ws next ->
separated_setter_rows t bs pl rows n bo arr tx log builder msg fence first kb next (snd target)).
Proof.
intros D start Sys At U P Work WS Before After (Live & _ & _ & hp & old & fresh & warm & Lay & Sep)
Loc Reader Order (Log & prior & address & lo & inner & OK & Rows & Inner) Run Time.
refine(setter_after_mark input ctxt s0 fuel sys s t lower ws item kb target bs pl rows n bo arr tx log builder msg fence first ret
D Sys At U P Work WS Before After Live Reader _ Run Time).
exists prior,address,lo,inner,hp,old,fresh,warm;split;[exact OK|]. refine(conj Rows(conj Lay _)).
intros b len c k [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|(-> & ->)] Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold segment_apart;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- apply in_app_or in I;destruct I as[In|In].
+ exact(apart_instances item r (Inner r In) b len c k Sg Seg).
+ destruct(Sep r In c k b len (or_intror Seg) Sg);[right|left];assumption.
- exact(Log c k Seg).
Qed.
End Qz2ed6.

Module Qz2ed7.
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
Import Qz1cd0 Qz228a Qz22cc Qz2147 Qz1a70 Qz2359 Qz1d89 Qz10bb Qzd Qz45e Qz1a9c Qz1eda Qzd6c Qz11a8 Qz7ca Qz30f Qz1d0 Qz1170 Qz2ebd Qz1e3 Qz1029 Qz15.
Import Qzd77 Qz2162 Qz24a0 Qz1f2f Qz1d8a Qz1f2b Qze13 Qzd5 Qz2ebe Qza01 Qz9b.
Import Qz2180 Qz214d Qz2165 Qz2150 Qz2151 Qz37d Qz136 Qz1c45 Qz1e Qz2ebf Qzf Qz84f Qza0 Qz2ef.
Import Qzb Qzd80 Qz1f32 Qz1f34 Qz2152 Qz12c Qzd81 Qzf20 Qza12 Qzf0f Qz1a0 Qz848 Qze02 Qz18d2 Qze32 Qz2ed1.
Import Qz24b0 Qz24bb Qz24aa Qz119b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem setter_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin addr rv:
mapped s ->w2n log+journal_bytes<=w2n tx ->readable_block s bs addr ->
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Ready ((Ix & prior & address & lo & inner & OK & Rows) & Q) Arg Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(conj(block_mark_keeps_account_index s t bs pl rows n bo arr tx log builder msg fence first rv Tables (proj1 Ix) M Run)
(readable_original_mark_index s t bs pl rows n bo arr tx log builder msg fence first addr rv Tables Ready M Arg Run)).
+ exists prior,address,lo,inner;split;[exact OK|].
exact(proj2(readable_storage_block_rows s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner addr rv
M After Ready Rows Arg Run)).
- refine(setter_mode_keep s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(readable_storage_mark_owned s t bs tx msg fence first addr rv O M Ready Arg Run Joined BsR TxR MsgR)).
Qed.
End Qz2ed7.

Module Qz2ed8.
Import Qz2ebf.
Import Qz2ecc Qz2e9e.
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
Import Qz1f0e Qz1cdf Qz22ad Qz20f8 Qz22b9 Qz214e Qz2155 Qz1f3e Qz10bb Qz12c Qzd Qzb Qz200 Qz136 Qz1f41 Qzf33 Qz1e Qze13 Qz19b9 Qz1abf Qz1ac1 Qz2ef Qz13ec Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qz2e9b Qz2e9c Qz2e86 Qzf Qza12 Qz1029 Qza01 Qz84f Qz118b Qz9b.
Import Qz2eca Qz2e7b Qz1f5c Qz2118 Qz1e3 Qz819 Qz1f55 Qzc75 Qz2ecb Qz2ece Qza14 Qz26 Qz7ca Qz15.
Import Qz24aa Qz24ab.
Import Qz2e75.
Import Qz2ed7 Qz2ed6 Qz24b0 Qz2ebe Qz2ed1 Qz1d89 Qz1a70 Qz22cc Qz1170 Qzd6c.
Import Qz21ff Qz2248.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1f48 Qz1cdd.

Import Qz2ed4 Qzd81.
Definition resumed_setter_cache {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws (Gd:row_guard):=
cache_placed x ws bs /\exists next,
cache_prefix x ws next kb bs pl rows n bo arr tx log builder msg fence first /\
cache_record_gaps bs tx msg next /\
separated_setter_rows x bs pl rows n bo arr tx log builder msg fence first kb next Gd.

Lemma resumed_cache_frame {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws (Gd:row_guard):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->state_frame y=state_frame x ->
resumed_setter_cache x bs pl rows n bo arr tx log builder msg fence first kb ws Gd ->
resumed_setter_cache y bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros B L E (Placed & next & C & Loc & Log & prior & address & low & inner & OK & Rows & Sep).
split;[exact(cache_placed_eq x y ws bs E Placed)|].
exists next;refine(conj(cache_frame_eq x y ws next kb bs pl rows n bo arr tx log builder msg fence first E C)(conj Loc(conj Log _))).
exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L E Rows).
Qed.

Theorem setter_read_post input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
(body=function_body guestFn_get_storage_original \/body=read_storage_suffix) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
(I c ->I t) /\call_records c t tx msg /\
(88<=w2n kb ->w2n kb+32<=w2n bs ->
(forall watch,cache_packet_word c msg watch ->cache_packet_word t msg watch) /\
resumed_setter_cache t bs pl rows n bo arr tx log builder msg fence first kb ws (snd origin)).
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,state_frame y=state_frame x ->I x ->I y).
{ intros x y E ((Ix & prior & address & lo & inner & OK & Rows) & Q).
split.
- split;[exact(read_indexes_state_frame x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(setter_mode_keep x y bs tx msg fence first origin (preserve_reservations_frame x y bs tx msg fence first E) Q). }
assert(PathCases:state_frame t=state_frame c \/exists en fin before last rv,
reached frame_dispatch_call sys (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame c /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached frame_dispatch_call sys after_storage_mark before /\evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) /\state_frame t=state_frame last).
{ destruct Choice as[->| ->].
- exact(original_read_split _ sys c t addr v At (path_code _ _ (proj1 Ms) _ _ At) Addr Run).
- exact(storage_read_split _ sys c t addr v At (path_code _ _ (proj1 Ms) _ _ At) Addr Run). }
destruct PathCases
as[E|(mark & marked & before & done_ & val & AtMark & Entry & A & Write & Next & _ & Path & Read & Exit)].
- split;[exact(Frame c t E)|split;[exact(call_records_frame c t tx msg E)|]].
intros _ _;split;[exact(cache_word_frame c t msg E)|]. apply(resumed_cache_frame c t bs pl rows n bo arr tx log builder msg fence first kb ws (snd origin) B L E).
split;[exact Placed|exists item;exact(conj Cache(conj Loc Clear))].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(readable_block_frame c mark bs addr Entry Key)as Rk.
pose proof(readable_block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) Rk Mm A Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(original_mark_forest c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val
Cache Placed Mm Entry A Write Next Cb)as(lo & hi & Minimum & Bound & Forest).
assert(Time:lower<=clock done_).
{ pose proof(reached_return_time _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(dispatch_reader_ready input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(ClearB:separated_setter_rows before bs pl rows n bo arr tx log builder msg fence first kb item (snd origin)).
{
destruct Clear as(Log & prior & address & low & inner & OK & Rows & Sep).
split;[exact Log|exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]]].
apply(rows_frame_step marked before bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Next).
exact(proj2(readable_storage_block_rows mark marked bs pl rows n bo arr tx log builder msg fence first prior kb address low inner addr val
Mm L Rk (rows_frame_step c mark bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Entry Rows) A Write)).
}
destruct(setter_after_mark_separated input ctxt s0 k sys before done_ lower ws item kb origin bs pl rows n bo arr tx log builder msg fence first v
D Sys Path U P Work WS B L Cb Loc Ready Order ClearB Read Time)as(Advance & Records & Sep).
split.
+ intro Init;apply(Frame done_ t Exit);apply Advance;apply(Frame marked before Next).
exact(setter_mark mark marked bs pl rows n bo arr tx log builder msg fence first kb origin addr val Mm L Rk
(Frame c mark Entry Init) A Write).
+ split.
1:{ refine(call_records_trans c mark t tx msg (call_records_frame c mark tx msg Entry) _).
refine(call_records_trans mark marked t tx msg (call_records_block mark marked bs pl rows n bo arr tx log builder msg fence first val _ _ Mm Write) _).
- destruct(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0.
- destruct Ck as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0.
- exact(call_records_trans marked before t tx msg (call_records_frame marked before tx msg Next)
(call_records_trans before done_ t tx msg Records (call_records_frame done_ t tx msg Exit))). }
intros K88 KB.
destruct Cb as(Live & Gap & KB0 & hp & o & f & w & Lay & Apart).
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & _).
destruct(dispatch_resume_prefix input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
hp o f w v D Sys Path U P Work ltac:(lia) Order Live Gap KB0 Lay Apart Ready Loc WS K88 KB Read Time)
as(Through & next & Gaps & Place & Prefix).
split.
{ intros watch W.
refine(cache_word_frame done_ t msg Exit watch (Through watch (cache_word_frame marked before msg Next watch _))).
exact(cache_word_mark mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
Mm Rk A Write (cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
Ck watch (cache_word_frame c mark msg Entry watch W)). }
apply(resumed_cache_frame done_ t bs pl rows n bo arr tx log builder msg fence first kb ws (snd origin) B L Exit).
split;[apply Place|exists next;exact(conj Prefix(conj Gaps(Sep next(proj1 Prefix))))].
apply(cache_placed_slab c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0. }
pose proof(original_mark_slab mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge & _);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal (@memory 64 _) Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal (@memory 64 _) Entry:memory mark=memory c).
Qed.

Theorem setter_read_suffix input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys body c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
I c ->separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
(body=function_body guestFn_get_storage_original \/body=read_storage_suffix) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Choice Run Cut.
exact(proj1(setter_read_post input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut) Init).
Qed.

Theorem setter_original input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys(function_body guestFn_get_storage_original)c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
I c ->separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
evaluate(function_body guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear.
exact(setter_read_suffix input ctxt s0 k lower sys (function_body guestFn_get_storage_original) c t
bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear (or_introl eq_refl)).
Qed.
End Qz2ed8.

Module Qz2ed9.
Import Base Classical.
Import words.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz9a8 Qz1f11 Qz1f12 Qz1a8e Qz1f13 Qz12c Qzb Qz1e Qze13 Qza0 Qzf0f Qzf20 Qzf Qz819 Qza12 Qza01 Qz17b6 Qz848 Qz1a0 Qz118b Qzd7b Qz1189 Qz89e Qze32.
Import Qz17dd Qz1f3e Qz1cdf Qz1f0e Qzd81 Qzd80 Qze0e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma linked_storage_mark {F}(s t:state 64 F)bs tx msg fence first (O:word 64->N->Prop):
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first O ->
O(block_key_address bs)64 ->linked_transaction_field s tx(Build_record_table 24 52 56 32) ->
storage_key_order bs tx ->has_word s(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->
runtime_tables_owning t bs tx msg fence first O /\
(forall b len a,O b len ->contained_word b len a ->memory t a=memory s a) /\
(forall ws cache kb pl rows n bo arr log builder,
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros BsR TxR MsgR M Tables Buffer (h & q & P & Q & R) Order K Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _ & Group & _ & Bounds).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & Slot & Width & _).
set(tab:=table_address item).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx tab key (proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 24=Word tab)by(change(gas_cell(state_frame en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(Mark:mark_slot en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
assert(Query:mark_key en tab key).
{
assert(In:List.In item((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
pose proof(proj2 Slot)as Read;change(gas_cell s tx 24=Word(table_address item))in Read.
change(gas_cell s tx 24=Word(table_address q))in Q;rewrite Q in Read;injection Read as Eq.
pose proof(reusable_address_unique s h hp q item (proj1 R)(proj1(proj1 Group item In))Eq)as Id.
subst q;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exists hp,item;split;[change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H|].
split;[reflexivity|split;[exact(truncate_row_frame s en hp item Entry R)|]].
right;unfold key.
refine(allocated_region_supplies_resident_query hp item (block_key_address bs) 8 _ _ _ _).
- apply aligned_align.
- rewrite Width;change(record_key_size spec)with 52;lia.
- exact(proj2(proj2(Bounds _ _ Buffer))).
- intros base len ptr width (-> & ->) Seg;exact(proj2(proj1 Group item In) _ _ _ _ Buffer Seg). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) Mark (linked_mark_support _ _ _ _ Query) T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
split;[exact Own|].
split.
2:{ intros ws0 cache kb pl rows n bo arr log builder Prefix.
apply(cache_frame_eq fin t ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(cache_read_set en fin ws0 cache kb bs pl rows n bo arr tx log builder msg fence first tab key (n2w 1) ret
(cache_frame_eq s en ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)
Mark (linked_mark_support _ _ _ _ Query) Me T Key V Body). }
intros b len a U C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Protected b len a U C).
Qed.
End Qz2ed9.

Module Qz2eda.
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
Import Qz9a8 Qzd80 Qz1a97 Qz1aa9 Qz1a9e Qz1f3d Qzb Qz172a Qz170b Qz1a9c Qzd6c Qz1e Qze13 Qz2ed9 Qz1a69 Qzf Qz819 Qza12 Qza01 Qz848 Qz1aef Qz118b Qz1189 Qz89e.
Import Qze0e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem linked_storage_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L:
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
linked_transaction_field s tx(Build_record_table 24 52 56 32) ->
R s ->has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
R t.
Proof.
intros R M After Order Links Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
set(key:=block_key_address bs).
destruct(linked_storage_mark s t bs tx msg fence first O BsR TxR MsgR M Tables (or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) Links Order K Run)as(Own & Keep & _).
destruct(checked_success_heap_growth (mark_read_call 24 "k") s t hp None ltac:(vm_compute;reflexivity) M H A Lim Run Logic.I)as(stop & Ptr & _ & Grow & _).
pose proof(tx_mark_mutable s t bs tx msg fence first O hp spec "k" key Tables Member M K Run
(or_intror(or_introl eq_refl)) H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+ refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
* exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
* intros b len Own;exact(Bounds b len(or_introl Own)).
+ intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(storage_mark_globals s t _ (proj1 M) Run);cbn;auto.
+ intros a Cell;exact(Keep tx 72 a TxR Cell).
+ intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+ intros q I b len a;exact(Inner q b len a I).
Qed.
End Qz2eda.

Module Qz2edb.
Import Qz2ebf.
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
Import Qz9a8 Qzd80 Qz22cc Qz1a70 Qz2153 Qzb Qzd6c Qz1e Qze13 Qz2ed1 Qz2ed9 Qz2eda Qz18d2 Qzf Qza01 Qz848 Qz118b Qz1189.
Import Qze0e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem setter_transaction_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
linked_transaction_field s tx(Build_record_table 24 52 56 32) ->
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Order Links ((Ix & prior & address & lo & inner & OK & Rows) & Q) Arg Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(transaction_storage_indexes s t bs pl rows n bo arr tx log builder msg fence first (block_key_address bs)
Tables Ix M Arg Run).
+ exists prior,address,lo,inner;split;[exact OK|].
exact(linked_storage_rows s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner
M After Order Links Rows Arg Run).
- refine(setter_mode_keep s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(linked_storage_mark s t bs tx msg fence first O BsR TxR MsgR M Joined (or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) Links Order Arg Run)).
Qed.
End Qz2edb.

Module Qz2edc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd80 Qz1f37 Qz1f0e Qz1cdf Qz1f5c Qz22ae Qz22af Qz2118 Qz24aa Qz1f2b Qz1cdd Qz1f5e Qz1cdb Qz12c Qzd Qz170a Qzb Qz197 Qz1b8 Qz170d Qz1727 Qz96 Qz169f Qzd6c Qz1e Qze13 Qzd5 Qza0 Qz2ed6 Qz2ed1 Qz2ebf Qz2ed9 Qz2eda Qz2edb Qzf Qz819 Qz1029 Qza01 Qz84f Qz1726 Qz848 Qz118b Qz89e Qzc7.
Import Qz2ed4.
Import Qze0e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem setter_current_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb target:
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb target in
let Clear:=fun x=>separated_setter_rows x bs pl rows n bo arr tx log builder msg fence first kb cache (snd target) in
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
I c ->Clear c ->88<=w2n ws ->cache_placed c ws bs ->
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
remaining_links c tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
readable_block c bs addr ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\readable_block mid bs addr /\
cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
cache_placed mid ws bs /\I mid /\Clear mid.
Proof.
intros I Clear Low Room Gap After Init SepRows WS Place M Addr Sk Order Links Cache Key Run.
pose proof(proj1 Init)as(_ & old & base & lo & inner & _ & (_ & (_ & _ & _ & _ & _ & Rc0 & _) & _)).
pose proof(proj1 M)as C.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
- pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(buffer_readable_block c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(readable_block_frame c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
split;[exact(transaction_readable_block x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
Rx (readable_block_frame z1 x1 bs addr eq_refl Kz) Mx (bind_same _ _ _) Mark)|].
pose proof(key_buffer_records c x1 bs pl rows n bo arr tx log builder msg fence first (proj1 Order)(proj2 Order)
G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
destruct(linked_storage_mark x1 mid bs tx msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto) ltac:(left;right;auto) ltac:(right;auto) Mx Rx
(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx) Order (bind_same _ _ _) Mark)
as(_ & Hold & Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:unchanged_around_bytes c x1(w2n(block_key_address bs))52)by exact U1.
split.
+ refine(cache_placed_slab c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
* apply(Hold (n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
* apply Buf;left;destruct Order;lia.
+ split.
* refine(setter_transaction_mark x1 mid bs pl rows n bo arr tx log builder msg fence first kb target
Mx After Order (proj1 Lx) _ (bind_same _ _ _) Mark).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target c x1
Low Room Order Gap After G1 D1 B1 (or_intror(or_intror Buf)) (proj1 Init)(proj2 Init)).
* destruct SepRows as(Log & prior & address & floor & items & OK & Rows & Sep).
split;[exact Log|exists prior,address,floor,items;split;[exact OK|split;[|exact Sep]]].
exact(linked_storage_rows x1 mid bs pl rows n bo arr tx log builder msg fence first prior kb address floor items
Mx After Order (proj1 Lx)
(key_buffer_rows c x1 bs pl rows n bo arr tx prior log kb address builder msg fence first floor items
(proj1 Order) Gap After G1 D1 B1 Buf Rows) (bind_same _ _ _) Mark).
Qed.
End Qz2edc.

Module Qz2edd.
Import Qz2ebf.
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
Import Qz1cdf Qz22cc Qz1f5c Qz24aa Qz1a70 Qz1d89 Qz1cdd Qz1f5e Qzb Qz200 Qz26 Qzd6c Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qz130e Qz1170 Qza0 Qz2e75 Qz2ed6 Qz2ed8 Qz2ed1 Qz2edc Qz1e3 Qzf Qz1029 Qz15 Qza01 Qz84f Qz118b.
Import Qz2ed4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem setter_current input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys read_storage_body c ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed c ws bs ->cache_record_gaps bs tx msg item ->storage_key_order bs tx ->
readable_block c bs addr ->has_word c(strlit "addr")addr ->
I c ->separated_setter_rows c bs pl rows n bo arr tx log builder msg fence first kb item (snd origin) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->88<=w2n ws ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
remaining_links c tx ->
evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Low Room Gap Min Sk Links Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,state_frame y=state_frame x ->I x ->I y).
{ intros x y E ((Ix & prior & address & lo & inner & OK & Rows) & Q).
split.
- split;[exact(read_indexes_state_frame x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(setter_mode_keep x y bs tx msg fence first origin (preserve_reservations_frame x y bs tx msg fence first E) Q). }
destruct(setter_current_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb origin
Low Room Gap L Init Clear Min Placed (path_mapped _ _ _ _ Ms At) Addr Sk Order Links Cache Key Run)
as(mid & last & Visit & End & Close & A & Readable & Cm & Pm & Im & Sep).
apply(Frame last t Close).
exact(setter_read_suffix input ctxt s0 k lower sys read_storage_suffix mid last bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys (Qz1e3.reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Visit))
U P Work WS B L Cm Pm Loc Order Readable A Im Sep (or_intror eq_refl) End Cut).
Qed.
End Qz2edd.

Module Qz2ede.
Import Qz2ebf.
Import Qz2ecc Qz2e9e.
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
Import Qz1ae5 Qz1f0e Qz1cdf Qz1f5c Qz2118 Qz24aa Qz2448 Qz1f55 Qz12c Qzd Qz2e78 Qz2e79 Qz200 Qzd9f Qz1bc4 Qz11a8 Qz1f41 Qzf38 Qz19b9 Qz2ec8 Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qz2ecf Qz2e9b Qz1e3 Qzf Qz1029 Qz15 Qz118b.
Import Qz2e75 Qz2ebd Qz22cc Qz22ad Qz45e Qzd6c Qz1e Qz136 Qz9b Qz2ef.
Import Qz1eda Qz7ca Qz2ebe Qz22bc.
Import Qz2ed0 Qz84f Qza01 Qz217c Qz1d89 Qz2ed1 Qz2ed2 Qz1170 Qz1a9c Qza14 Qz1bc3.
Import Qz2e7b Qz21ff Qz1f5e.
Open Scope N_scope.
Import Qzb Qz2edd Qz1cdd Qz1f5e Qz169f.
Import Qz2ed8 Qz2ed6 Qz2ed4 Qz2ebf Qz10bb Qz1cd0 Qz228a Qz1f15 Qzf0f Qza12 Qz214e Qz2155 Qzf33 Qze13 Qz22ad Qz214d.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma setter_readable {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb dispatchOrigin target (Gd:row_guard):
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb (dispatchOrigin,target,Gd) ->
readable_block s bs target.
Proof.
intros ((Reads & prior & address & lo & inner & _ & (_ & (_ & _ & _ & _ & _ & Tables & _) & _)) & _ & Key).
destruct Key as[Sep|Created].
+ assert(Q:lookup_key s bs tx target).
{ destruct Sep as[Before|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Reads Before)|now left]. }
pose proof Tables as(hp & _ & _ & _ & H & Al & _).
destruct(block_read_target s bs target hp H Al (proj2(key_facts_of_lookup s bs tx target Reads Q)))
as(tab & Slot & h & r & Ph & Addr & Row & K).
destruct(proj2 Reads)as(h0 & r0 & P0 & Slot0 & Row0 & Size).
assert(r=r0)by(apply(reusable_address_unique s h h0 r r0 (proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
+ destruct(proj2(created_key_reads s bs tx msg fence first target Created Reads))
as(h & r & H & Slot & Row & Size & Q).
exists h,r;exact(conj H(conj Slot(conj Row(conj Size(or_intror Q))))).
Qed.

Theorem current_cache_from_original input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys opcode h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,sys))) ->
witness_cache_after_workspaces start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
cache_record_gaps bs tx msg cache ->
mapped h ->remaining_links h tx ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
target_slot_safe ev cm kb ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->readable_block h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed h ws bs ->w2n kb+128<=w2n ws ->
(forall u p ol ort v z,lreach opcode h original_phrase u ->
Qz1d0.entry_call u(strlit "get_storage_original")read_args p ol ort ->
evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v),z) ->
separated_setter_rows (set_locals ol(dec_clock u)) bs pl rows n bo arr tx log builder msg fence first kb cache Gd) ->
lreach opcode h site x ->calls_here site(strlit "get_storage")args ->
Qz1d0.entry_call x(strlit "get_storage")args body ls rt ->
body=read_storage_body /\
has_word(set_locals ls(dec_clock x))(strlit "addr")target /\
remaining_links (set_locals ls(dec_clock x)) tx /\
(forall watch,(forall u ol,lreach opcode h original_phrase u ->
cache_packet_word(set_locals ol(dec_clock u)) msg watch) ->
cache_packet_word(set_locals ls(dec_clock x))msg watch) /\
resumed_setter_cache (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Clear Lex Call En.
destruct(sstore_current_site h x site args Lex Call)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_located_target h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args body ls rt (lreach_code _ _ _ _ (proj1 M)Lex) Tx Call En)as(-> & Ax).
split;[reflexivity|split;[exact Ax|]].
assert(E:state_frame(set_locals ls(dec_clock x))=state_frame z)by(rewrite Resume;reflexivity).
destruct(receipt_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Cache u original_phrase read_args Visit Called)as(_ & _ & _ & _ & Earlier).
destruct(store_original_layout h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target original_phrase read_args op ol ort
M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> & Pc & C & K & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Visit)Called Enter)as Hit.
destruct(proj2(setter_read_post input ctxt s0 k lower sys (function_body guestFn_get_storage_original)
(set_locals ol(dec_clock u)) z bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) target ws cache value
D Sys (Qz1e3.reached_trans _ _ _ _ _ _ At Hit) U P Work WS B L C Pc Loc Order K Addr
(Clear u _ ol ort value z Visit Enter Read) (or_introl eq_refl) Read Cut))as(OriginalRecords & Cached).
split.
- exact(proj2(call_records_frame z (set_locals ls(dec_clock x)) tx msg E)
(proj2 OriginalRecords(proj2(call_records_frame u (set_locals ol(dec_clock u)) tx msg eq_refl)(proj2 Earlier HeadLinks)))).
- destruct(Cached K88 ltac:(lia))as(Move & After).
split;[|exact(resumed_cache_frame z (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first kb ws Gd B L E After)].
intros watch Before;exact(cache_word_frame z _ msg E watch (Move watch (Before u ol Visit))).
Qed.
End Qz2ede.

Module Qz2edf.
Import Qz2ebf.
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
Import Qz1ae5 Qz1f0e Qz1cdf Qz1f5c Qz2118 Qz24aa Qz2448 Qz1f55 Qz12c Qzd Qz2e78 Qz2e79 Qz200 Qzd9f Qz1bc4 Qz11a8 Qz1f41 Qzf38 Qz19b9 Qz2ec8 Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qz2ecf Qz2e9b Qz1e3 Qzf Qz1029 Qz15 Qz118b.
Import Qz2e75 Qz2ebd Qz22cc Qz22ad Qz45e Qzd6c Qz1e Qz136 Qz9b Qz2ef.
Import Qz1eda Qz7ca Qz2ebe Qz22bc.
Import Qz2ed0 Qz84f Qza01 Qz217c Qz1d89 Qz2ed1 Qz2ed2 Qz1170 Qz1a9c Qza14 Qz1bc3.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition store_row_head {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
exists prior old address lo items,Gd address items /\floored_rows s bs pl rows n bo arr tx prior log old address builder msg fence first lo items.

Definition store_row_calls {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
let I:=fun x:state 64 F=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->calls_here site f args ->I x ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z.

Theorem dispatch_store_rows input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->readable_target bs tx msg fence first s ev ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
store_cache_head s bs pl rows n bo arr tx log builder msg fence first ->
store_row_head s bs pl rows n bo arr tx log builder msg fence first Gd ->
store_row_calls s lower ev bs pl rows n bo arr tx log builder msg fence first Gd ->
store_driver_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target M Journal Time Head (prior & old & address & lo & items & OK & Rows) Calls.
split;[exact Head|].
intros h At E site args x body ls rt v z Lex Here _ _ _ _ kb cm target Kb Ptr Cell.
destruct(dispatch_store_seed input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At E Ev Warm Core Target Head)as(_ & key & ptr & addr & Fr & Name & Key & Fit & _ & P & C & Query).
rewrite Kb in Key;injection Key as <-;rewrite Ptr in P;injection P as <-;rewrite Cell in C;injection C as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & w & _ & _ & Max & BT & TF & FM & MF & FH & Bs & Ts & _) & _) & _).
destruct Core as(bs0 & tx0 & B & T & _ & Reads).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
destruct(dispatch_journal_bounds input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg & J & _ & Gap & Before & After).
rewrite Journal in J;injection J as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & buf & Low & _ & BL & Buf & Room).
rewrite Bs in BL;injection BL as <-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord buf))in Buf.
rewrite (f_equal (@globals _ _) E:globals h=globals s)in Kb;rewrite Kb in Buf;injection Buf as <-.
assert(Init:tracked_setter h bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd)).
{ refine(conj(conj(read_indexes_state_frame s h bs tx E Reads) _) (conj (fun X R=>R) Query)).
exists prior,address,lo,items;split;[exact OK|].
exact(rows_frame_step s h bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E
(storage_buffer_rows s bs pl rows n bo arr tx prior log old kb address builder msg fence first lo items ltac:(lia) Rows)). }
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u L.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Hit.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site Hit)as(b & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 M) Hit),Bs in Hb;injection Hb as <-;exact Sk. }
assert(Key:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite (f_equal (@globals _ _) E:globals h=globals s)).
pose proof(reached_return_time _ _ _ _ At)as Cut.
destruct(evaluate(opcode,h))as[r t]eqn:Run.
change(2701131776<=w2n kb)in Low.
destruct(setter_prefix h t ev bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) lower r site x args
(path_mapped _ _ _ _ M At) Name Fr Key ltac:(lia) Room Fit Order Gap After All
(Calls h At E kb cm target Key Ptr Cell) Init Run (N.le_trans _ _ _ Time Cut) Lex Here)as(Ready & Pass & Mode).
split;[|exact(conj Ready Pass)].
intro New;destruct Mode as[Bad|Good];[|exact Good].
exfalso;exact(created_key_in_heap h bs tx msg fence first target New Bad).
Qed.
End Qz2edf.

Module Qz2ee0.
Import Qz2ebf.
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
Import Qzd80 Qz22cc Qz1a70 Qz2152 Qz1f34 Qz1f32 Qz12c Qzd Qzb Qzd6c Qz1e Qz2ed1 Qz18d2 Qzf Qza12 Qz1a0 Qze32.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The warm storage table is selected by the message field. The key
   workspace may be below or above the header after table growth. *)
Theorem setter_warm_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin r hp key value ret:
mapped s ->w2n log+journal_bytes<=w2n tx ->
tracked_setter s bs pl rows n bo arr tx log builder msg fence first kb origin ->
gas_cell s msg 160=Word(table_address r) ->truncate_row s hp r ->heap_ptr_at s hp ->
warm_query r hp key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After ((Ix & prior & address & lo & items & OK & Rows) & Mode) Slot Tr H Q T K V Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(storage_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first _ _ _ ret
Tables Ix (or_intror Slot) M T K V Run).
+ exists prior,address,lo,items;split;[exact OK|].
exact(warm_query_rows s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items r hp key value ret
M After Rows (or_intror Slot) Tr H Q T K V Run).
- refine(setter_mode_keep s t bs tx msg fence first origin _ Mode).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X Tables RX)as Joined.
apply(runtime_table_restriction t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(warm_query_owned s t bs tx msg fence first r hp key value ret Ow BsR TxR MsgR M Joined
(or_intror Slot) Tr H Q T K V Run)).
Qed.
End Qz2ee0.

Module Qz2ee1.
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
Import Qz1cd0 Qz228a Qz22cc Qz2147 Qz1a70 Qz2359 Qz1d89 Qz10bb Qzd Qz45e Qz1a9c Qz1eda Qzd6c Qz11a8 Qz7ca Qz30f Qz1d0 Qz1170 Qz2ebd Qz1e3 Qz1029 Qz15.
Import Qzd77 Qz2162 Qz24a0 Qz1f2f Qz1d8a Qz1f2b Qze13 Qzd5 Qz2ebe Qza01 Qz9b.
Import Qz2180 Qz214d Qz2165 Qz2150 Qz2151 Qz37d Qz136 Qz1c45 Qz1e Qz2ebf Qzf Qz84f Qza0 Qz2ef.
Import Qzb Qzd80 Qz1f32 Qz1f34 Qz2152 Qz12c Qzd81 Qzf20 Qza12 Qzf0f Qz1a0 Qz848 Qze02 Qz18d2 Qze32 Qz2ed1.
Import Qz1cdf Qz24ad Qzf11 Qzf1f Qz2ee0 Qz1f0e Qzf2b Qzf33 Qz2e7b Qz1727 Qz169f Qz95b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem setter_warm_call {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb target:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tracked_setter c bs pl rows n bo arr tx log builder msg fence first kb target ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
tracked_setter t bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Fit Gap After (Rows & Mode) Run.
destruct(proj1(readable_storage_warm_trace c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run))
as(e & u & hp & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & E).
pose proof(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target c e
Low Fit Order Gap After G D B (or_intror(or_intror W)) Rows Mode)as Pre.
destruct(setter_warm_update e u bs pl rows n bo arr tx log builder msg fence first kb target b hp
(block_key_address bs) (n2w 1) rv Me After Pre Slot Tr H (or_intror Q) T K V Body)as(Ru & Qu).
refine(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target u t
Low Fit Order Gap After (f_equal (@globals _ _) E) (f_equal (@memaddrs _ _) E) (f_equal (@be _ _) E) _ Ru Qu).
left;intros ptr _;rewrite (f_equal (@memory _ _) E:memory t=memory u);reflexivity.
Qed.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem setter_warm_site {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
target site args body ls rt v:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
storage_key_order bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb target ->
Qz1d0.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
tracked_setter z bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Gap After Lex Here (Rows & Mode) En Run.
destruct(proj1(receipt_before_reads h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache) x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
refine(setter_warm_call e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb target
Mx Fr Name (All site x Lex) (child_access_rows_frame x e fl ev c d eq_refl Car) L Order
(cache_frame_eq x e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)
Low Fit Gap After _ Run).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb target x e
Low Fit Order Gap After eq_refl eq_refl eq_refl (or_introl(fun _ _=>eq_refl)) Rows Mode).
Qed.
End Qz2ee1.

Module Qz2ee2.
Import Qz1ba7 Qz1b21 Qza12 Qz2e86.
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
Import Qz1ae5 Qz1f0e Qz1cdf Qz1f5c Qz2118 Qz24aa Qz2448 Qz1f55 Qz12c Qzd Qz2e78 Qz2e79 Qz200 Qzd9f Qz1bc4 Qz11a8 Qz1f41 Qzf38 Qz19b9 Qz2ec8 Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qz2ecf Qz2e9b Qz1e3 Qzf Qz1029 Qz15 Qz118b.
Import Qz2e75 Qz2ebd Qz22cc Qz22ad Qz45e Qzd6c Qz1e Qz136 Qz9b Qz2ef.
Import Qz1eda Qz7ca Qz2ebe Qz22bc.
Import Qz2ed0 Qz84f Qza01 Qz217c Qz1d89 Qz2ed1 Qz2ed2 Qz1170 Qz1a9c Qza14 Qz1bc3.
Import Qz2ed4.
Import Qz21ff Qz18b3 Qz89e.
Import Qz2ed5 Qz21cc Qz1cd5.
Open Scope N_scope.
Import Qzb Qz2edd Qz1cdd Qz1f5e Qz169f.
Import Qz2ede Qz214d Qz214e.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Import Qz2edf Qz2ee1 Qz2ed8 Qz2ed6 Qz2ebf Qz10bb.
(* This predicate only refers to the source of the dispatch. The
   directory may be re-read with a different heap or cache at the call. *)
Definition write_guard {F}(s:state 64 F)bs tx msg fence first frames:row_guard:=
fun _ items=>reserved_chain s bs tx msg fence first frames ->
forall p r,List.In(p,r)frames ->forall base len,relocated_segment s p base len ->
forall q,List.In q items ->apart_from(watched_region base len)q.

Definition store_source {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
store_cache_head s bs pl rows n bo arr tx log builder msg fence first /\
exists ws item old,live_cache s ws item /\
separated_setter_rows s bs pl rows n bo arr tx log builder msg fence first old item Gd.

Import Qz2e9e.
Definition storage_read_steps {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):=
forall h,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
let I:=fun x:state 64 F=>tracked_setter x bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->(I x ->I z) /\
(f=strlit "get_storage" ->forall watch,(forall u ol,lreach opcode h original_phrase u ->
cache_packet_word(set_locals ol(dec_clock u)) msg watch) ->
cache_packet_word(set_locals ls(dec_clock x))msg watch).

Theorem store_row_calls_from_reads input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->caller_table_links s ->readable_target bs tx msg fence first s ev ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
store_source s bs pl rows n bo arr tx log builder msg fence first Gd ->
storage_read_steps s lower ev bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev (child & rec & a & b & Fr & Lo & Gap & Stack & L) Core LinksAt Target U P Cut M Journal (Head & cw & item & old & Live & Log & floor & address & lo & items & OK & Rows & Apart)
h At E kb cm target Kb Ptr Cell I site fn args x body ls rt v z Cases Lex Call En Run Time.
pose proof(proj1 Stack)as Ch;unfold active_child in Ev,Ch;rewrite Ev in Ch;injection Ch as <-.
pose proof(proj1 L)as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(dispatch_journal_bounds input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg & J & _ & KeyGap & Before & After).
rewrite Journal in J;injection J as <-.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & key & Low & _ & BL & Key & Fit).
rewrite Bs in BL;injection BL as <-.
assert(Ks:FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite <-(f_equal (@globals _ _) E:globals h=globals s);exact Kb. }
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Key.
rewrite Ks in Key;injection Key as <-.
change(2701131776<=w2n kb)in Low.
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Ks)
as(Order & ws & cache & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St & Lh).
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u Visit.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Visit))as Hit.
destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site Hit)as(b0 & Hb & Sk).
rewrite(dispatch_block_same s u _ (proj1 M) Hit),Bs in Hb;injection Hb as <-;exact Sk. }
destruct Cases as[Warm|Other].
- subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
refine(setter_warm_site h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache (h,target,Gd) site args body ls rt v
(path_mapped _ _ _ _ M At) Lh (proj1 St) Fr Kb ltac:(lia) Fit Order _
(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)
KeyGap After Lex Call Pre En Run).
exact All.
- destruct(live_cache_unique s ws cache cw item (proj1 Cache) Live)as(-> & ->).
assert(Initial:separated_setter_rows h bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ split;[exact Log|exists floor,address,lo,items;split;[exact OK|split;[|exact Apart]]].
exact(rows_frame_step s h bs pl rows n bo arr tx floor log kb address builder msg fence first lo items Before After E
(storage_buffer_rows s bs pl rows n bo arr tx floor log old kb address builder msg fence first lo items ltac:(lia) Rows)). }
pose proof(rows_before_original h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd
(path_mapped _ _ _ _ M At) Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All
(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache) Before KeyGap After Initial)as Reads.
destruct Core as(bs0 & tx0 & B & T & Code & Read).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
assert(Ix:lookup_indexes s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Read)).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) Ix Target)
as(cm0 & target0 & Ptr0 & Cell0 & Safe & Readable).
assert(Mem:memory h=memory s)by exact(f_equal (@memory _ _) E).
unfold gas_cell in Ptr0,Cell0;rewrite <-Mem in Ptr0,Cell0.
unfold gas_cell in Ptr,Cell;rewrite Ptr in Ptr0;injection Ptr0 as <-;rewrite Cell in Cell0;injection Cell0 as <-.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as ChCache.
destruct Other as[Original|Current].
2:{ subst fn.
destruct(LinksAt bs tx Bs Ts)as(_ & Linked & _).
assert(HeadLinks:remaining_links h tx).
{ apply(proj2(call_records_frame s h tx msg E)).
unfold remaining_links;split;apply Linked;cbn[tx_rows List.In];tauto. }
assert(Sep:forall u p ol ort v0 z0,lreach opcode h original_phrase u ->
Qz1d0.entry_call u(strlit "get_storage_original")read_args p ol ort ->
evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v0),z0) ->
separated_setter_rows (set_locals ol(dec_clock u)) bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ intros u p ol ort v0 z0 Visit Ent R0.
assert(Here:calls_here original_phrase(strlit "get_storage_original")read_args)by(split;reflexivity).
exact(Reads u original_phrase read_args ol Visit Here). }
destruct(current_cache_from_original input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt Gd D Site At U P Cut Work WS Before After Loc
(path_mapped _ _ _ _ M At) HeadLinks Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All Safe Ptr Cell
(readable_block_frame s h bs target E Readable) ChCache (cache_placed_eq s h ws bs E Placed) PW Sep Lex Call En)
as(-> & Addr & Links & Transfer & Place & fresh & Prefix & Gaps & Clear).
split;[|intros _;exact Transfer]. intro Pre.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lex)Call En)as Enter.
pose proof(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) x (set_locals ls(dec_clock x))
ltac:(lia) Fit Order KeyGap After eq_refl eq_refl eq_refl (or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre))as Init.
exact(setter_current input ctxt s0 k lower s (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) target ws fresh v
D Site (Qz1e3.reached_trans _ _ _ _ _ _ At Enter) U P Work WS Before After Prefix Place Gaps Order
(setter_readable _ bs pl rows n bo arr tx log builder msg fence first kb h target Gd Init) Addr Init
Clear ltac:(lia) Fit KeyGap ltac:(lia) (All site x Lex) Links Run Cut). }
subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
pose proof(Reads x site args ls Lex Call)as Required.
destruct(store_original_layout h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt
(path_mapped _ _ _ _ M At) Lh (proj1 St) Fr Kb ltac:(lia) Fit Order All Safe Ptr Cell
(readable_block_frame s h bs target E Readable) ChCache (cache_placed_eq s h ws bs E Placed) PW Lex Call En)
as(-> & Pc & C & K & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lex)Call En)as Enter.
refine(setter_original input ctxt s0 k lower s (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) target ws cache v
D Site (Qz1e3.reached_trans _ _ _ _ _ _ At Enter) U P Work WS Before After C Pc Loc Order K Addr _
Required Run Cut).
exact(setter_buffer_step bs pl rows n bo arr tx log builder msg fence first kb (h,target,Gd) x (set_locals ls(dec_clock x))
ltac:(lia) Fit Order KeyGap After eq_refl eq_refl eq_refl (or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre)).
Qed.

Theorem store_driver_from_source input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first (Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
active_child s ev ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
live_lookup_core s ->caller_table_links s ->readable_target bs tx msg fence first s ev ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
store_source s bs pl rows n bo arr tx log builder msg fence first Gd ->
store_driver_duties start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core LinksAt Target U P M Journal Cut Source.
pose proof Source as(Head & ws & item & old & _ & _ & prior & address & lo & items & OK & Rows & _).
refine(dispatch_store_rows input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core Target M Journal Cut Head ltac:(exists prior,old,address,lo,items;exact(conj OK Rows))
_).
intros h At E kb cm target K Ptr Cell I site fn args x body ls rt v z Cases Lex Call Pre En Run Time.
exact(proj1(store_row_calls_from_reads input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core LinksAt Target U P Cut M Journal Source h At E kb cm target K Ptr Cell site fn args x body ls rt v z Cases Lex Call En Run Time) Pre).
Qed.
End Qz2ee2.

Module Qz2ee3.
Import Qz2ebf.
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
Import Qz1cd5 Qz1f5c Qz1a94 Qzd77 Qz12c Qz1cd4 Qz1a9f Qz1a9c Qza0 Qzf0f Qz2e75 Qz2ec0 Qz2ebc Qz2ec7 Qz2ee2 Qz1ba7 Qz1b21 Qza0f Qzd81 Qz819 Qza12 Qzc46.
Open Scope N_scope.
Import ListNotations.

(* A single row list witnesses both storage access and journal replay. *)
Lemma rows_protect_journal {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo inner b len:
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(forall r,List.In r inner ->forall c k,instance_segments r c k ->segment_apart b len c k) ->
journal_separated x tx log b len.
Proof.
intros(prior & (count & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv) & _) Safe cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q & I & A).
destruct(Ext hp old fresh warm Lay)as(Group & _).
destruct(proj1 Group q (in_or_app _ _ _ (or_introl I)))as(Rq & _).
assert(q=r)by exact(reusable_address_unique x hp h q r Rq R A).
subst q;exact(Safe r I c k Seg).
Qed.

Lemma rows_parked {F}(x:state 64 F) frames bs pl rows n bo arr tx log buf address msg fence first lo inner:
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo inner ->
(forall r,List.In r inner ->apart_from
(fun b len=>exists p q,List.In(p,q)frames /\relocated_segment x p b len)r) ->
parked_journal x frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Rows Safe;split.
- destruct Rows as(prior & (count & H) & _).
exists address,count,prior,inner;exact H.
- intros p q I b len Seg.
refine(rows_protect_journal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r InR c k S;apply(Safe r InR b len c k);[exists p,q;auto|exact S].
Qed.

(* Before cache growth no inner table can intersect a cache segment.
   The same argument applies to old segments after partial relocation. *)
Theorem store_from_low_cache {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item floor kb address lo inner (Gd:row_guard):
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
w2n bs<=w2n log ->
floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner ->
Gd address inner ->store_source s bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros W Low Place Gap Rows OK.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Rt & _ & Ext & _) & _).
pose proof(receipt_cache_initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)as Head.
split;[exact Head|].
destruct Rt as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Cap & BT & TF & FM & MF & FH & _).
exists ws,item,kb;split.
- exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(cache_regions_frame s s bs hp ws item W ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
- pose proof(cache_regions_fit s bs ws item Low W)as Fit.
split.
+ intros b len Seg;right;exact(N.le_trans _ _ _ (proj2(proj2(Fit b len(or_intror Seg)))) Gap).
+ exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S;left.
destruct(Ext hp old fresh warm Lay)as(Group & _).
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r c k
Group (in_or_app _ _ _ (or_introl I)) S)as Floor.
specialize(Fit b len(or_intror Seg));lia.
Qed.

Lemma load_from_low_cache {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames ws item:
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->cache_placed s ws bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first frames ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first /\load_packet_gap s frames.
Proof.
intros W Low Place Rt (owns & _ & Above).
split;[exact(receipt_cache_initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)|].
pose proof(cache_regions_fit s bs ws item Low W)as Fit.
destruct Rt as(hp0 & os & fs & ws0 & _ & _ & _ & BT & TF & FM & _).
destruct W as(K & (_ & Sl) & _ & _ & B & V & Str & T).
intros hp w q C.
destruct(cache_transfer (state_frame s) s hp w q eq_refl eq_refl eq_refl C)as(K' & (_ & Sl') & _ & _ & B' & V' & Str' & T').
change(FLOOKUP(globals s)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as <-.
assert(E:q=item).
{ refine(reusable_address_unique s hp bs q item
(conj B'(conj V'(conj Str'(fresh_contents_reusable _ _ _ _ _ _ T'))))
(conj B(conj V(conj Str(fresh_contents_reusable _ _ _ _ _ _ T)))) _).
change(gas_cell s ws 32=panSem.Word(table_address q))in Sl';congruence. }
subst q;intros b len c k (p & r & I & Rel) Seg;right.
pose proof(proj2(Above p r I b len Rel));specialize(Fit c k(or_intror Seg));lia.
Qed.
End Qz2ee3.

Module Qz2ee4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2eb6 Qz2e86 Qzc46 Qz17db Qz1f55 Qz1bd Qz819 Qza12.
Open Scope N_scope.

Lemma cache_gap_of_instance {F}(s:state 64 F) msg hp ws item:
witness_storage_cache s hp ws item ->w2n ws<=w2n msg ->
apart_from(recipient_region msg)item ->recipient_cache_gap s msg.
Proof.
intros(W & (_ & Slot) & _ & _ & R) Low Apart top w i (W1 & (_ & Slot1) & _ & _ & R1).
rewrite W in W1;injection W1 as <-.
rewrite Slot in Slot1;injection Slot1 as Addr.
rewrite <-(read_ready_instance s top i R1),<-Addr,(read_ready_instance s hp item R).
exact(conj Low Apart).
Qed.
End Qz2ee4.

Module Qz2ee5.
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
Import Qz1f0e Qz2e78 Qz2eb3 Qz200 Qzf33 Qza0 Qz1d0 Qz2eb6 Qz2ee4 Qz2e75 Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Theorem receipt_load_from_owner input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
receipt_cache_owner s bs pl rows n bo arr tx log builder msg fence first ->
load_cache_head start s ev rec /\recipient_cache_gap (state_frame s)msg.
Proof.
intros D start Site Links Owner.
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Kb & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Kb)
as(_ & ws & item & WS & Work & _ & Loc & _ & Prefix & Apart).
pose proof(cache_frame_eq s (state_frame s) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Frame.
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b;split;[exact Links|].
intros key Eq;change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Eq.
unfold Qz1622.evm_key_name in Kb;rewrite Kb in Eq;injection Eq as <-.
exists ws,item;exact(conj Work(conj Apart Frame)).
- destruct Frame as((hp & _ & _ & _ & _ & Cache) & _).
pose proof(proj1 Links)as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply(cache_gap_of_instance (state_frame s) msg hp ws item Cache ltac:(lia)).
intros c len d size (-> & ->) Seg;exact(proj2(proj2(Loc d size Seg))).
Qed.
End Qz2ee5.

Module Qz2ee6.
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

Import Qz1c00 Qz1f75 Qz1f76 Qz1d9b Qz1d9a Qz20c6 Qz12c Qzd Qzb Qz1418 Qz13eb Qz1b30 Qzfc2 Qz200 Qz96 Qz136 Qzd9f Qzfc5 Qz483 Qz487 Qz1c3d Qz1c40 Qz1c30 Qz1e Qz13b8 Qzfa Qz20c7 Qz1d0 Qz489 Qza0 Qza1 Qz432 Qz1930 Qz1e3 Qzf Qz15 Qz35c Qz11ad Qzaf.
Import Qzda6 Qz769 Qz1f44 Qz1f41 Qz11c0 Qz20cb Qz13e3 BBCopy.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate dispatcher.

Theorem light_log_dispatch {F}(start a out:state 64 F) ev rec l op:
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state a ev rec ->watched_logs (state_frame a) ev rec l ->placed_frame_buffer a ev ->guest_arenas a ->copy_ready a ->evaluate(frame_dispatch_call,a)=(None,out) ->
qbb a ev rec out.
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(copy_cells a ev Bf Ba (Ready ev (proj1(proj1 St))))as(H32 & G64 & Gas & Align & _).
assert(Al:len_aligned a ev)by(eexists;exact(conj H32 Align)).
set(gas:=load_table(memory a)ev 64)in *.
set(height:=load_table(memory a)ev 16).
assert(H16:gas_cell a ev 16=Word height)by apply load_cell_word.
set(P:=qbb a ev rec).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y)by(intros;apply(qbb_frame a x y ev rec);assumption).
set(en_d:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w op)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(log_dispatch_frame en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:state_frame en=state_frame a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:memory_globals en=memory_globals a)by(unfold memory_globals;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(executing_stack_data a en ev rec MG St)as Sen.
assert(W:watched_logs en ev rec l)by(change(watched_logs (state_frame en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev & _) & _).
assert(Bfen:placed_frame_buffer en ev)by exact(buffer_data_transfer a en ev MG Bf).
assert(Baen:guest_arenas en)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact Ba).
assert(H16e:gas_cell en ev 16=Word height)by(unfold gas_cell in *;rewrite Mem;exact H16).
assert(G64e:gas_cell en ev 64=Word gas)by(unfold gas_cell in *;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:log_meter en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(metered_data a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(log_meter_body start en ev rec l _ gas height Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
destruct(PP en o zz(reached_root _ _)L0 Body Lf)as((Sz & _) & Bz & _ & Oz & _).
refine(conj(conj Sz _)Bz);intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem). }
split;[exact(frame_call_banked a out ev rec _ Fetch M Fe Gap (fun z r E G=>proj1(Transfer z r E G))Call)|].
refine(proj2(buffered_handler_frame_call a out ev rec _ Fetch M Fe Gap (conj(proj1 St)Bf) _ Call)).
intros z r E Fz;destruct(Transfer z r E Fz)as((Sz & _) & Bz);exact(conj(proj1 Sz)Bz).
Qed.
End Qz2ee6.

Module Qz2ee7.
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

Import Qz1c00 Qz1f75 Qz1f76 Qz1d9b Qz1d9a Qz20c6 Qz12c Qzd Qzb Qz1418 Qz13eb Qz1b30 Qzfc2 Qz200 Qz96 Qz136 Qzd9f Qzfc5 Qz483 Qz487 Qz1c3d Qz1c40 Qz1c30 Qz1e Qz13b8 Qzfa Qz20c7 Qz1d0 Qz489 Qza0 Qza1 Qz432 Qz1930 Qz1e3 Qzf Qz15 Qz35c Qz11ad Qzaf.
Import Qz20c9 Qz20ca Qz20cb Qz1a0 Qz9b.
Import Qz20cc Qz1b53 Qzf0e Qz2e8 Qz362 Qzee5 Qzeb Qz6f Qz13e3.
Import Qzf20 Qz20c8 Qzda6 Qz769 Qz20ce BBCopy Qz2ee6.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem watched_log_footprint {F}(start a out:state 64 F) ev rec l op (hp:word 64) (Q:word 64->Prop):
frame_log_storage a ev l hp Q ->
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state a ev rec ->watched_logs(state_frame a)ev rec l ->
placed_frame_buffer a ev ->guest_arenas a ->copy_ready a ->evaluate(frame_dispatch_call,a)=(None,out) ->
log_footprint a out ev rec hp Q.
Proof.
intros Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(copy_cells a ev Bf Ba (Ready ev (proj1(proj1 St))))as(H32 & G64 & Gas & AlignLen & _).
assert(Al:len_aligned a ev)by(eexists;exact(conj H32 AlignLen)).
set(gas:=load_table(memory a)ev 64)in *.
set(height:=load_table(memory a)ev 16).
assert(H16:gas_cell a ev 16=Word height)by apply load_cell_word.

pose proof Storage as(data & count & cap & H & Hi & _ & _ & _ & _ & _ & _ & Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c A;exact(proj1(Cells c A))).
set(P:=fun z:state 64 F=>log_footprint a (state_frame z) ev rec hp Q).
assert(Pcl:forall x y,state_frame y=state_frame x ->P x ->P y)by(unfold P;intros x y E;now rewrite E).
set(en_d:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w op)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(log_dispatch_frame en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:state_frame en=state_frame a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:memory_globals en=memory_globals a)by(unfold memory_globals;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(executing_stack_data a en ev rec MG St)as Sen.
assert(W:watched_logs en ev rec l)by(change(watched_logs (state_frame en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev & _) & _).
assert(Bfen:placed_frame_buffer en ev)by exact(buffer_data_transfer a en ev MG Bf).
assert(Baen:guest_arenas en)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact Ba).
assert(H16e:gas_cell en ev 16=Word height)by(unfold gas_cell in *;rewrite Mem;exact H16).
assert(G64e:gas_cell en ev 64=Word gas)by(unfold gas_cell in *;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:log_meter en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(metered_data a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite G;exact H).
pose proof(log_guard_body start en ev rec l _ gas height hp Q Hen Hi Below Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:launch_flow o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)Q en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply vector_origin_start|]. change(frame_log_storage(state_frame en)ev l hp Q);rewrite SFa;exact Storage. }
destruct(PP en o zz(reached_root _ _)Init Body Lf)as(((Sz & _) & _ & Arena & _) & B & T & Keep & Slots & stop & Le & _ & _ & _ & _ & Hs & Lim & _).
destruct Arena as(h & fp & sp & (Hh & _) & _ & _ & _ & _ & _ & Align & _).
unfold heap_ptr_at in Hs;rewrite Hh in Hs;injection Hs as <-.
rewrite G in B,T;rewrite Mem in Keep;unfold gas_cell in Slots;rewrite Mem in Slots.
exact(conj(proj1 Sz)(conj B(conj T(conj Keep(conj Slots(ex_intro _ h(conj Hh(conj Align(conj Le Lim))))))))). }
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Transfer z _ Run Logic.I).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Mz:mapped z)by exact(mapped_preserved _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(caught_handler_body u out exn(proj1 Mz)Er Handler)as(err & ls & v & rv & -> & Arg & Body & End).
set(entry:=set_locals ls(dec_clock u))in *.
assert(Pre:log_footprint a entry ev rec hp Q)by exact(Transfer z _ Run eq_refl).
destruct Pre as((Ev & Cur & Empty & _) & B & T & Keep & Slots & stop & Hs & Align & Bounds).
destruct(exception_frame_keys entry v ev rec err rv(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Body)as(Keys & Words).
pose proof(executing_stack_floor a ev rec St)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
assert(MemO:memory out=memory v)by exact(f_equal (@memory 64 F)End).
assert(GO:globals out=globals v)by exact(f_equal (@globals 64 F)End).
split;[exact(proj1(proj1(proj1(light_log_dispatch start a out ev rec l op Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call))))|].
rewrite GO,(Keys(strlit "bs")ltac:(cbn;tauto)),(Keys(strlit "ts")ltac:(cbn;tauto)).
split;[exact B|split;[exact T|split]].
+ intros c A;rewrite MemO,Words;[exact(Keep c A)|].
specialize(Below c A);split;[intros i I E;subst c;rewrite Off in Below by(cbn in I;intuition lia);lia|intros ->;lia].
+ split.
* intros i I;rewrite<-(Slots i I);unfold gas_cell;rewrite MemO;apply Words;split.
-- intros j' J' E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J';intuition lia);cbn in J';intuition lia.
-- intro E;apply(f_equal w2n)in E;rewrite Off,R32 in E by lia;lia.
* exists stop;split;[unfold heap_ptr_at;rewrite GO,Keys by(cbn;tauto);exact Hs|exact(conj Align Bounds)].
Qed.

(* A scratch log vector is already above the message. For a grown vector
   only the lower edge of the allocation matters to these two reads. *)
Definition log_target_floor {F}(a:state 64 F) ev (msg:word 64):=
forall l data,gas_cell a ev 88=panSem.Word l ->gas_cell a l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+40<=w2n data.

Lemma log_target_cells {F}(start a out:state 64 F) ev rec l op bs tx msg fence first owns:
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
160<=op<=164 ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state a ev rec ->watched_logs(state_frame a)ev rec l ->
placed_frame_buffer a ev ->guest_arenas a ->copy_ready a ->evaluate(frame_dispatch_call,a)=(None,out) ->
runtime_tables_owning a bs tx msg fence first owns ->
gas_cell out ev 112=gas_cell a ev 112 /\
(log_target_floor a ev msg ->gas_cell out msg 32=gas_cell a msg 32).
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call
(hp & old & fresh & warm & H & _ & Max & _ & _ & _ & Size & Room & _).
change(w2n heap_limit)with scratchStart in Max.
assert(Storage:frame_log_storage a ev l hp (fun c=>log_target_floor a ev msg /\c=(msg+n2w 32)%w)).
{ change(watched_logs a ev rec l)in Logs.
destruct Logs as((_ & l' & data & n & cap & Slot & Vec & Low & High & Pos & Fit & End & _) & _ & Ptr).
rewrite Ptr in Slot;injection Slot as <-.
exists data,n,cap;refine(conj H(conj Max(conj Vec(conj Pos(conj Fit(conj Low(conj High(conj End _)))))))).
intros c (Floor & ->);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia).
split;[lia|left].
destruct(N.lt_ge_cases (w2n data) scratchStart)as[Heap|Scratch];[|lia].
specialize(Floor l data Ptr (proj1 Vec) Heap);lia. }
destruct(watched_log_footprint start a out ev rec l op hp _ Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call)
as(_ & _ & _ & Keep & Slots & _).
exact(conj (Slots 112 (or_introl eq_refl))(fun Floor=>Keep _ (conj Floor eq_refl))).
Qed.
End Qz2ee7.

Module Qz2ee8.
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
Import Qz1f75 Qz12c Qz1b20 Qz1f6e Qz2ec1 Qz2ee7 Qz1b21 Qza0.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Lemma packet_log_target {F}(x s:state 64 F) ev msg rec l:
memory s=memory x ->receipt_packet_floor x ev msg ->watched_logs (state_frame s) ev rec l ->
log_target_floor s ev msg.
Proof.
intros E Floor (( _ & Log) & _) p d Slot Ptr Low.
pose proof(packet_floor_log x s ev msg _ E Floor Log p d Slot Ptr Low);lia.
Qed.

Lemma packet_destruct_bounds {F}(x s:state 64 F) ev msg rec:
memory s=memory x ->receipt_packet_floor x ev msg ->full_packet s ev rec ->
(forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,relocated_segment s ev b len ->w2n msg+176<=w2n b).
Proof.
intros E Floor (tab & keys & nodes & ord & cap & size & stride & _ & _ & _ & Owned & _).
split;[exact(packet_floor_log x s ev msg _ E Floor Owned)|].
intros base len R;apply(Floor base len);left.
unfold relocated_segment,gas_cell in R;now rewrite E in R.
Qed.
End Qz2ee8.

Module Qz2ee9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20e4 Qz202b Qz1c2c Qz45f Qz362 Qz1418 Qz13eb Qz13e3 Qz200 Qz136 Qzd9f Qzfc5 Qz1c07 Qz202d Qz1cb2 Qz2084 Qz1e Qz202c Qz1c8c Qz1c82 Qz1c17 Qz1c19 Qz1c22 Qz4c7 Qz2029 Qz1c25 Qz1d0 Qzf Qz15 Qz1b2b Qz1429 Qz1c23 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Lemma packet_memory_bank input ctxt s0 k a u v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
read_memory_code a v ->eval a frame_opcode_fetch=Some(ValWord(n2w v)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->mapped a ->guest_arenas a ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words a u ev rec /\placed_frame_buffer u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(executing_stack_floor a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- exact(keccak_dispatch_banks input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena
(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site) Body).
- destruct(copy_cells a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ exact(copy_dispatch_banks input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(copy_dispatch_banks input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(rdc_dispatch_banks input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(mcopy_dispatch_banks input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(mload_dispatch_bank a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(mload_keeps_buffer a u Ma Arena Fetch Body
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold active_child in Act,A;rewrite Act in A;injection A as <-;exact Out.
- exact(output_dispatch_banks input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(checked_store_fields a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ exact(store_op_dispatch_bank_in_range true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas (or_introl Cap) Align Roof Body).
+ exact(store_op_dispatch_bank_in_range false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas (or_introl Cap) Align Roof Body).
Qed.

Lemma packet_memory_writes input ctxt s0 k a u v ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
read_memory_code a v ->eval a frame_opcode_fetch=Some(ValWord(n2w v)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->mapped a ->guest_arenas a ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
placeP a ev rec l ->
placeP u ev rec l /\
forall x,kept_class ev rec x ->handler_outside ev rec x ->w2n rec<=w2n x ->
x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x) ->
cellP a ev rec x(memory a x) ->memory u x=memory a x.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap Place.
pose proof(executing_stack_floor a ev rec L)as Lo.
pose proof(keccak_ready_at_dispatch start a M (declaration_base guestAst _ s0 D) Site)as ReadyK.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- split;[exact(keccak_dispatch_place input ctxt s0 k a u ev rec l D Site Fetch Ma Fr Gap Lo Buf Arena Place ReadyK Body)|].
intros x C H R N32 N40 _ P.
exact(keccak_dispatch_cell input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(copy_cells a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ split;[exact(copy_dispatch_place input ctxt s0 k a u true ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(copy_dispatch_cell input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ split;[exact(copy_dispatch_place input ctxt s0 k a u false ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(copy_dispatch_cell input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ split;[exact(rdc_dispatch_place input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(rdc_dispatch_cell input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+ split;[exact(mcopy_dispatch_place input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Lo Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(mcopy_dispatch_cell input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- split;[exact(mload_dispatch_place a u ev rec l Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 _ P;exact(mload_dispatch_cell a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- split;[exact(output_dispatch_place input ctxt s0 k a u rev ev rec l D Site Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 O P;exact(output_dispatch_cell input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 O Buf Arena P Body).
- destruct(checked_store_fields a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ split;[exact(wide_store_dispatch_place a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(wide_store_dispatch_cell a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+ split;[exact(byte_store_dispatch_place a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(byte_store_dispatch_cell a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End Qz2ee9.

Module Qz2eea.
Import Qz2ec3.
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
Import Qz1b26 Qz1bc8 Qz1cef Qz1bfd Qz1c00 Qz22f8 Qz2262 Qz20b0 Qz1c18 Qz1c10 Qz257 Qz362 Qz13e7 Qz13eb Qz1b30 Qz200 Qz96 Qz1b20 Qz36a Qz26 Qz9af Qz1719 Qz171a Qz1bc3 Qz1bc4 Qz1c07 Qz1e Qz13b8 Qzfa Qz1b17 Qz1b27 Qz1b1a Qz1d0 Qz2ec4 Qz2ec2 Qz1b21 Qzf20 Qzf Qz819 Qz15 Qz1b2b Qza01 Qz84f Qzc81 Qz1a0 Qz1c70 Qz1c71 Qz9b.
Import Qz1c19 Qz1c17 Qzfc5 Qzaf.
Import Qz2ee9 Qz20e4 Qz45e Qz1c25 Qz4c7 Qz45f Qz2084.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst dispatcher.

(* Memory operations, arithmetic, BLOCKHASH and TLOAD each preserve the words above the root message.
   Share the proof that this covers all relocated packet arrays. *)
Theorem packet_arithmetic_keeps input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l (byte:word 8) bs tx msg fence first owns PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call a ->(((read_arithmetic byte \/w2n byte=64) \/w2n byte=92) \/read_memory_code a (w2n byte)) ->w2n sponge_frontier<=w2n bs ->
(read_memory_code a (w2n byte) ->placed_frame_buffer a ev) ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
current_chain a ev rec tail ->runtime_tables_owning a bs tx msg fence first owns ->
evaluate(frame_dispatch_call,a)=(None,out) ->receipt_packet_stack a msg ->ordered_segments a PropertyOfSegment ->
(forall x,owned_packet_cell a ev x ->memory out x=memory a x) /\
xinv ev rec tail l out /\ observed_equal a out ev rec /\ ordered_segments out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
pose proof Live as(_ & Ps & _).
pose proof Live as(Sx & (Act & Tl & _) & Pl & L88).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(initialized_dispatch_after_digits input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
change(w2n heap_limit)with scratchStart in Hi.

assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Obs:observed_equal a out ev rec).
{ destruct Cases as[Cases|LoadOp].
2:{ exact(proj2(proj1(packet_memory_bank input ctxt s0 k a out _ ev rec D Ms Site LoadOp Fetch Call M Arena Sx (Buf LoadOp) Fe Gap))). }
destruct Cases as[Arith|Tload].
- assert(Price:priced_arithmetic_byte(n2w(w2n byte))=true).
{ destruct Arith as[Ar|Eq];[exact(proj2(log_arith_checks byte Ar))|rewrite Eq;vm_compute;reflexivity]. }
exact(proj2(arithmetic_frame_banks input ctxt s0 k a out ev rec _ D Site Price Fetch M Fe Gap Sx Call)).
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
exact(proj2(tload_frame_bank input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)). }
assert(Effects:placeP out ev rec l /\
FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") /\
(forall x,w2n msg+176<=w2n x ->w2n x+8<=w2n hp ->memory out x=memory a x) /\
(forall x,kept_class ev rec x ->handler_outside ev rec x ->scratchStart<=w2n x ->
w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory out x=memory a x)).
{ destruct Cases as[Cases|LoadOp].
2:{ destruct(packet_memory_writes input ctxt s0 k a out _ ev rec l D Ms Site LoadOp Fetch Call M Arena Sx (Buf LoadOp) Fe Gap (conj Sx(conj Pl L88)))as(Placed & Protect).
pose proof(keccak_ready_at_dispatch start a Ms (declaration_base guestAst _ s0 D) Site)as Rdy.
destruct(memory_read_interval input ctxt s0 k a out _ ev rec hp D Site LoadOp Rdy M Arena Sx (Buf LoadOp) Fetch Fe Low Gap Hp Hi Call)as(_ & Keys & Wint).
split;[exact Placed|split;[exact(Keys(strlit "heap_ptr")(or_introl eq_refl))|split]].
- intros x L H;exact(Wint x ltac:(lia) ltac:(lia)).
- intros x Cls Hd _;exact(Protect x Cls Hd). }
destruct Cases as[Cases|Tload].
2:{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k a D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n heap_limit)with scratchStart;lia))as(Ok1 & Ok2).
assert(Sk:forall q u,reached frame_dispatch_call a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(block_key_address bs)+52<=scratchStart)by lia.
split;[exact(tload_dispatch_place input ctxt s0 k a out ev rec l D Site Fetch M Fe Gap(conj Sx(conj Pl L88))Call)|].
destruct(tload_hole_dispatch input ctxt s0 k a out ev rec kb(block_key_address bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
- intros x L H;exact(Wint x ltac:(split;right;lia) ltac:(lia)).
- intros x Cls Hd Sa _ _ _ _ Cell;exact(tload_dispatch_cell input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa Cell Call). }
destruct Cases as[Ar|Eq].
- pose proof(proj1(log_arith_checks byte Ar))as Check.
split;[exact(arith_dispatch_place2 input ctxt s0 k a out ev rec l ws _ D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)|].
destruct(arith_interval_dispatch2 input ctxt s0 k a out ev rec _ ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+ intros x L H;exact(Wint x ltac:(lia) ltac:(lia)).
+ intros x Cls Hd Sa _ _ _ _ Cell;exact(arith_dispatch_cell2 input ctxt s0 k a out ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia) Cell Call).
- assert(Check:ancestor_dispatch_check(n2w(w2n byte))=true)by(rewrite Eq;exact ancestor_byte_checked).
assert(Lb:w2n bs+80<=scratchStart)by lia.
split;[exact(anc_dispatch_place start a out ev rec l bs _ Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)|].
destruct(anc_interval_dispatch start a out ev rec _ bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+ intros x L H;exact(Wint x ltac:(lia) ltac:(lia)).
+ intros x Cls Hd Sa _ _ _ _ Cell;exact(anc_dispatch_cell start a out ev rec x bs _ Ms Site Check Fetch Fe Gap Cls Hd Bs Lb ltac:(right;lia) Cell Call). }
destruct Effects as((Wo & Plo & L88o) & Heap & Wint & High).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
(* relocated heap words lie above the workspace *)
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n msg+176<=w2n x /\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
pose proof(FloorAtInput ev rec tail Chain p r I b len (or_introl Rs))as Mb.
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
assert(Keep:forall x,owned_packet_cell a ev x ->memory out x=memory a x).
{ intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[Hlow|X].
{ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A Hlow)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2). }
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x).
{ intros i I;unfold outside_interval;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(High x Cls Hd Sa (proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra)) Out (conj Sx(conj(Ba x Bm)eq_refl))).
}
split;[exact Keep|].
split.
2:{ split;[exact Obs|].
refine(ordered_steady a out ev rec tail root stack PropertyOfSegment Chain N Tl Old (proj1 Wo) Obs
(ample_headers a out ev rec (proj1 Chain) (proj1(proj1 Wo)) Fe Act (fun x A _=>Keep x A)) _).
intros b0 len0 Alloc.
refine(packet_headers_preserved a out ev rec Fe Act (fun a A _=>Keep a A) b0 len0 Alloc).
}
split;[exact Wo|split;[|exact(conj Plo L88o)]].
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite Heap;exact(conj H Bd).
- exact Keep.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
Qed.

Theorem packet_arithmetic input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l (byte:word 8) bs tx msg fence first owns PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call a ->(((read_arithmetic byte \/w2n byte=64) \/w2n byte=92) \/read_memory_code a (w2n byte)) ->w2n sponge_frontier<=w2n bs ->
placed_frame_buffer a ev ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
current_chain a ev rec tail ->runtime_tables_owning a bs tx msg fence first owns ->
evaluate(frame_dispatch_call,a)=(None,out) ->receipt_packet_stack a msg ->ordered_segments a PropertyOfSegment ->
xinv ev rec tail l out /\ observed_equal a out ev rec /\ ordered_segments out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
exact(proj2(packet_arithmetic_keeps input ctxt s0 k a out root stack ev rec tail l byte bs tx msg fence first owns PropertyOfSegment
D Site Cases Front (fun _=>Buf) Arena Fetch M N Live Chain Rt Call FloorAtInput Old)).
Qed.
End Qz2eea.

Module Qz2eeb.
Import Qz2ec3.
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
Import Qz1cef Qz21dd Qz20e4 Qz45f Qz13eb Qz13e3 Qz45e Qz200 Qz136 Qzfc5 Qz26 Qz2084 Qz1e Qz1928 Qz1d0 Qzf20 Qze74 Qzf Qz1e3 Qz15 Qz1a0 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The priced and memory cases share one table frame. The latter can
   touch the sponge workspace, so use only the interval starting at bs. *)
Lemma packet_read_regions input ctxt s0 k a out ev rec (op:word 8) bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call a ->
(priced_stack_at a op \/read_memory_code a (w2n op)) ->
w2n sponge_frontier<=w2n bs ->placed_frame_buffer a ev ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
runtime_tables_owning a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
evaluate(frame_dispatch_call,a)=(None,out) ->preserves_regions a out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M Fe Gap X Rt Prefix Run.
pose proof Rt as(hp & os & fs & ws & Hp & _ & Max & _).
pose proof(executing_stack_floor a ev rec X)as Low.
assert(Effect:(forall key,List.In key table_global_keys ->FLOOKUP(globals out)key=FLOOKUP(globals a)key) /\
forall p,w2n bs<=w2n p ->w2n p+8<=w2n hp ->memory out p=memory a p).
{ destruct Cases as[Price|Mem].
- destruct(priced_dispatch_footprint a out ev rec hp op Price Fetch M Fe Low Gap (proj1 X) Hp Max Run)
as(_ & Keys & Write).
split;[intros key I;apply Keys;apply in_or_app;now left|intros p _ End;exact(Write p End)].
- assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(memory_read_interval input ctxt s0 k a out (w2n op) ev rec hp D Site Mem
(keccak_ready_at_dispatch start a Ms (declaration_base guestAst _ s0 D) Site)
M Arena X Buf Fetch Fe Low Gap Hp Max Run)as(_ & Keys & Write).
split;[exact Keys|intros p L End;exact(Write p (N.le_trans _ _ _ Front L) End)]. }
destruct Effect as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
intros extra T;exists extra;split;[|auto].
refine(arith_runtime2 a out bs tx msg fence first extra owns(w2n bs)T Rt Prefix (N.le_refl _) _ _ _ Dom Be _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros h H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;exact Keep.
Qed.

Import Qz20b0 Qz36a Qz13b8 Qz2ec4 Qz2ec5 Qz2eea Qz2ec2 Qz1b30.

Lemma packet_nonwriter_owner input ctxt s0 k a out root stack ev rec tail l (op:word 8) bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call a ->
((read_arithmetic op \/w2n op=64 \/w2n op=92) \/priced_stack_at a op \/read_memory_code a (w2n op)) ->
w2n sponge_frontier<=w2n bs ->placed_frame_buffer a ev ->guest_arenas a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->current_chain a ev rec tail ->
runtime_tables_owning a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
evaluate(frame_dispatch_call,a)=(None,out) ->receipt_packet_stack a msg ->
packet_owner a bs tx msg fence first ->receipt_order a ->
((read_arithmetic op \/w2n op=64 \/w2n op=92) ->preserves_regions a out bs tx msg fence first) ->
packet_owner out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N X C Rt Prefix Run Old Own Order Read.
refine(packet_owner_move a out bs tx msg fence first Own _ _).
- destruct Cases as[Ar|Other];[exact(Read Ar)|].
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
exact(packet_read_regions input ctxt s0 k a out ev rec op bs tx msg fence first owns D Site Other
Front Buf Arena Fetch M Fe Gap (proj1 X) Rt Prefix Run).
- intros Q Prev.
destruct Cases as[Ar|[Price|Mem]].
+ refine(proj1(proj2(proj2(packet_arithmetic input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site _ Front Buf Arena Fetch M N X C Rt Run Old (conj Prev Order)))));tauto.
+ pose proof Rt as(hp & os & fs & ws & Hp & _ & Max & _).
exact(proj1(proj2(proj2(packet_priced input ctxt s0 k a out root stack ev rec tail op hp l Q
D Site Price Fetch M N X Hp Max C Run (conj Prev Order))))).
+ exact(proj1(proj2(proj2(packet_arithmetic input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site (or_intror Mem) Front Buf Arena Fetch M N X C Rt Run Old (conj Prev Order))))).
Qed.
End Qz2eeb.

Module Qz2eec.
Import Qz12c.
Import Qz2ec3.
Import Qz47f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f62 Qz1b7f Qz20b0 Qz1a70 Qz45f Qz13e7 Qz13e8 Qz13e2 Qz1b30 Qz1f6e Qz200 Qz96 Qz274 Qz206 Qz207 Qz203 Qzc4 Qz36a Qzd9f Qz26 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz2df Qz2ef Qz1c59 Qz1c5b Qz7ca Qz7cd Qzeb Qz1c5a Qz1928 Qz2018 Qz2008 Qz1ee8 Qz1b41 Qz1c02 Qz1d0 Qza0 Qza1 Qz2ea5 Qz2eea Qz2ec4 Qz2ec1 Qz2ec2 Qz1e3 Qzf20 Qzf Qz1feb Qz15 Qz6f Qz352 Qz1b7e.
Import Qz1f71 Qzfc5.
Import Qz20e4 Qz45e.
Import Qz20af BBCopy Qz1429.
Import Qz2ec5 Qz2eeb Qz21dd.
Import Qz1c01 BBPc Qz47f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_segments_frame (s t:S) Q:
state_frame t=state_frame s ->packet_segments s Q ->packet_segments t Q.
Proof.
intros Frame Old ev rec tail (E & R & Ch) p r I b len Item.
rewrite(f_equal (@globals 64 _) Frame:globals t=globals s)in E,R.
pose proof(spill_chain_memory t s ev rec _ (eq_sym (f_equal (@memory 64 _)Frame)) Ch)as Chain.
apply(Old ev rec tail (conj E(conj R Chain)) p r I b len).
change(packet_allocations (state_frame s) p b len);rewrite <-Frame;exact Item.
Qed.

Lemma packet_stack_frame (s t:S) msg:
state_frame t=state_frame s ->receipt_packet_stack s msg ->receipt_packet_stack t msg.
Proof. exact(packet_segments_frame s t (above_message msg)). Qed.

Lemma packet_owner_frame (s t:S) bs tx msg fence first:
state_frame t=state_frame s ->packet_owner s bs tx msg fence first ->packet_owner t bs tx msg fence first.
Proof.
intros Same (owns & R & All);exists owns.
exact(conj(preserve_reservations_frame s t bs tx msg fence first Same owns R)
(packet_segments_frame s t owns Same All)).
Qed.

Definition packet_read_step (start:S) bs tx msg fence first (Live:S->Prop):=
forall x a u (op:word 8),Live x ->(read_arithmetic op \/w2n op=64 \/w2n op=92) ->
state_frame a=state_frame x ->reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->
preserves_regions a u bs tx msg fence first.

Theorem packet_unchanged_chain {F}(start s t:state 64 F) ev rec tail l:
packet_full_head start s ->current_chain s ev rec tail ->clock t<=clock s ->
observed_equal s t ev rec ->xinv ev rec tail l t ->
packet_full_head start t.
Proof.
intros(B & X) Cs Time Obs Xt.
pose proof B as(ev0 & rec0 & tail0 & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof Cs as(E & R & C).
destruct(proj1 Live)as(V & Cur & _);unfold active_child in V;rewrite E in V;injection V as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s ev rec _ Spill _ C)as Eq;injection Eq as ->.
destruct(X ev rec tail Cs)as(_ & Pk).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a)by(intros a A;apply Obs;split;[right;exact A|intro Ea;subst a;rewrite R32 in A;lia]).
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch Time Obs)as(Sp & La).
assert(Bt:parked_banks(memory t)tail=true)by(rewrite(parked_banks_observed s t root stack ev rec tail Nest High);exact Banks).
destruct(X ev rec tail Cs)as((l0 & Xs) & _).
pose proof Xs as(_ &(_ & Tl & _) & _).
pose proof(parked_packets_frame s t root stack ev rec tail Nest Tl Pk High)as Pt.
pose proof Xt as(St & _).
pose proof(proj1 St)as(Et & Crt & _).
assert(Ct':current_chain t ev rec tail)by exact(conj Et(conj Crt Sp)).
split.
- exists ev,rec,tail,root,stack;split;[exact St|split;[exact Nest|split;[exact Sp|split;[exact La|exact Bt]]]].
- intros ev' rec' tail'(E' & R' & C').
unfold active_child in Et;rewrite Et in E';injection E' as <-;rewrite Crt in R';injection R' as <-.
pose proof(chain_determined t ev rec _ Sp _ C')as Eq2;injection Eq2 as <-.
exact(conj(ex_intro _ l Xt)Pt).
Qed.

Definition packet_live {F}(Live:state 64 F->Prop) (start:state 64 F) bs tx msg fence first x:=
Live x /\packet_full_head start x /\receipt_packet_stack x msg /\packet_owner x bs tx msg fence first /\receipt_order x.

Lemma packet_history_forget {F}(Live:state 64 F->Prop) start bs tx msg fence first head x:
live_history (packet_live Live start bs tx msg fence first) head x ->live_history Live head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- exact(history_next _ _ a b IH Past On Run (proj1 La) (fun On'=>proj1(Lb On'))).
Qed.

Definition receipt_packet_ranges {F}(head:state 64 F) lower (Live:state 64 F->Prop):=
forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
lower<=clock x ->live_history Live head x ->
forall a(op:word 8),state_frame a=state_frame x ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
List.In(w2n op)packet_ranges ->copy_ready a /\forall ev,active_child a ev ->store_range_check(memory a)ev=true.

Lemma packet_remaining_byte {F}(a:state 64 F)(op:word 8):
~(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)) ->
~priced_stack_at a op ->
(List.In(w2n op)packet_ranges ->copy_ready a /\forall ev,active_child a ev ->store_range_check(memory a)ev=true) ->
List.In(w2n op)packet_writers.
Proof.
intros Ex P Ranges.
assert(N:~read_arithmetic op)by(intro Ar;apply Ex;left;left;now left).
assert(B:w2n op<>64)by(intro H;apply Ex;left;left;now right).
assert(T:w2n op<>92)by(intro H;apply Ex;left;now right).
assert(No:~read_memory_code a (w2n op))by(intro H;apply Ex;now right).
destruct(pending_read_byte a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C & St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold packet_ranges in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.

Definition receipt_packet_steps {F}(start head:state 64 F) lower bs tx msg fence first (Live Aux:state 64 F->Prop):=
forall x y j,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->
Aux x ->banked_buffer_head start x ->packet_full_head start x ->receipt_packet_stack x msg ->packet_owner x bs tx msg fence first ->receipt_order x ->
(cleanup_step(dec_clock x)y j ->gas_cell y msg 32=gas_cell x msg 32 /\packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y) /\
(forall pc u (op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~(((read_arithmetic op \/w2n op=64) \/w2n op=92) \/read_memory_code a (w2n op)) ->
evaluate(frame_dispatch_call,a)=(None,u) ->state_frame y=state_frame u ->
reached driver head frame_dispatch_call a ->lower<=clock u ->
~cleanup_step(dec_clock x)y j ->y=leave_dispatch(dec_clock x)u pc ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->packet_full_head start y /\receipt_packet_stack y msg /\packet_owner y bs tx msg fence first /\receipt_order y).
End Qz2eec.

Module Qz2eed.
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
Import Qz1d87 Qz227f Qz2244 Qz2247 Qz227c Qz2837 Qz2839 Qz283a Qz2769 Qz2241 Qz283f Qz283d Qz22a8 Qz2235 Qz227b Qz259a Qz2842 Qz2843 Qz2246 Qz20d3 Qz24e0 Qz24e2 Qz2448 Qz223d Qz1f6b Qz24e5 Qz10bb Qz309 Qz12c Qzd Qz258 Qz1cc8 Qz45e Qz200 Qz96 Qz1b20 Qzd9f Qzfc5 Qz26 Qz30a Qz483 Qz1cb5 Qz1d1 Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qza14 Qza0 Qz769 Qz1b21 Qz1e3 Qzf Qz819 Qz1197 Qz1029 Qz15.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz15.entry_call boot main start ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->state_frame h=state_frame s ->
caller_path emit_mark emit_phrase mid opcode h ->
forall b len,relocated_segment s ev b len ->forall p,contained_word b len p ->
memory mid p=memory s p) ->
forall h site args x,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
heap_in_range x /\deletion_prefix s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(before_deletion h x site args (fun u=>heap_in_range u /\deletion_prefix s u ev tx msg) Mh
_ _ _ At Here).
- intros u v Data Dom Be (Range & Pre).
split;[apply(same_heap_range u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(deletion_prefix_data s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(readable_emit_branch_covered input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _ (or_introl(or_introl eq_refl)))))as(top & _ & _ & _ & Hp & Al & Max & BT' & TF' & FM' & MF' & FH' & _).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _ (or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(deletion_cell_location s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' & len & Seg & Word)].
+ exact(proj2(proj2(Prefix p Watch))).
+ exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call (_ & Pre).
pose proof(readable_emit_branch_covered input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h u q argv Trail Name))as Prefix.
pose proof(watch_header s u ev l Slot (fun p Watch=>proj2(proj2(Prefix p (or_introl Watch)))))as Header.
pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
exact(deletion_emit_call input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log builder msg fence first q argv body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Ptr Msg Tx Packet Seed Header
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) Trail Name En Call Pre).
Qed.

Theorem indexed_destruct_body_buffer input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz15.entry_call boot main start ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
placed_frame_buffer h ev ->placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(destruct_high_words input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
assert(GL:call_global_check(strlit "frame_mem_ptr")(preserves_key(strlit "frame_mem_ptr") 22)opcode=true)by(vm_compute;reflexivity).
pose proof(full_globals_sound _ _(preserves_key_sound (strlit "frame_mem_ptr") 22)_ GL h t r (proj1(path_mapped _ _ _ _ M Hit)) Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Cells:forall off,List.In off [24;32;40] ->gas_cell t ev off=gas_cell h ev off).
{ intros off I.
assert(Small:off<=40)by(cbn in I;intuition lia).
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
refine(destruct_clear_flow h t ev r lower (ev+n2w off)%w (path_mapped _ _ _ _ M Hit) Eh Fr _ ltac:(lia) _ Run Flow Bound).
- intros i J E;apply(f_equal w2n)in E;cbn in I,J;rewrite Off,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L (ev+n2w off)%w ltac:(lia)). }
unfold placed_frame_buffer,load_table;unfold gas_cell in Cells.
rewrite Keep,(Cells 24 ltac:(cbn;auto)),(Cells 32 ltac:(cbn;auto)),(Cells 40 ltac:(cbn;auto));auto.
Qed.

Theorem indexed_destruct_chain_ready input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz15.entry_call boot main start ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
rj_inv s ev rec tail l bs tx msg fence first x ->
Qz1d0.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv s ev rec tail l bs tx msg fence first z) ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Emit t Call.
pose proof(proj1 B)as N.
refine(destruct_chain_dispatch main start s t root stack ev rec tail l bs tx msg fence first Site Fetch
(path_mapped _ _ _ _ M Site) N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(reached_return_time _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(indexed_destruct_body_buffer input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log h y r Hit Eq Run Flow Low _).
change(placed_frame_buffer(state_frame h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(destruct_chain_flow h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _
(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq (proj1(proj2 B))) Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(destruct_query_rj input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4: exact(Q ltac:(cbn[Qz283d.destruct_queries map In];auto) At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(deletion_site_rj s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X & C & Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.

Theorem indexed_destruct_chain_complete input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz15.entry_call boot main start ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
placed_frame_buffer s ev ->
log_tail_apart s ev tail ->
forall t,evaluate(frame_dispatch_call,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\placed_frame_buffer t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Apart t Call.
pose proof(proj1 B)as N.
refine(indexed_destruct_chain_ready input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(emit_relocation_step input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal (emit_site_branch h x site args At Here))as Rel.
pose proof(readable_emit_prefix_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(watch_header s x ev l (proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Hit)(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
exact(emitter_chain input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v
D Map (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) N
(rj_frame x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)
(emitter_slots s y root stack ev rec tail l bs tx msg fence first N (proj1(proj2 X))
(rj_frame x y s root stack ev rec tail l bs tx msg fence first N eq_refl J) Log Apart
(relocation_trans s x y _ _ _ _ _ Rel (relocation_frame x y _ _ _ _ _ eq_refl)) Header) Run).
Qed.
End Qz2eed.

Module Qz2eee.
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
Import Qz1d87 Qz227f Qz2244 Qz2247 Qz227c Qz2837 Qz2839 Qz283a Qz2769 Qz2241 Qz283f Qz283d Qz22a8 Qz2235 Qz227b Qz259a Qz2842 Qz2843 Qz2246 Qz20d3 Qz24e0 Qz24e2 Qz2448 Qz223d Qz1f6b Qz24e5 Qz10bb Qz309 Qz12c Qzd Qz258 Qz1cc8 Qz45e Qz200 Qz96 Qz1b20 Qzd9f Qzfc5 Qz26 Qz30a Qz483 Qz1cb5 Qz1d1 Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qza14 Qza0 Qz769 Qz1b21 Qz1e3 Qzf Qz819 Qz1197 Qz1029 Qz15.
Import SourceSemantics.
Import Qz2eed Qz1bc3 Qz1cb0 Qz1f41 Qz1418 Qz26 Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition destruct_fields (s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
exists root stack tail l bs pl rows n bo arr tx log builder msg fence first a b,
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s /\
readable_target bs tx msg fence first s ev /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reserved_log s bs tx msg fence first ev /\log_tail_apart s ev tail.

Theorem light_destruct_dispatch input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
destruct_fields s ev rec ->placed_frame_buffer s ev ->qbb s ev rec t.
Proof.
intros D start U P Site Fetch Run Time
(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B0 & Loc & Init & Journal & Log & Apart) Pb.
pose proof(proj1 Init)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k s D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
destruct(indexed_destruct_chain_complete input ctxt s0 k frame_dispatch_call s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms (reached_root _ _) Fetch B0 Loc Order Floor Cut Init Journal Log Pb Apart t Run)as(((X & _) & _ & Obs) & Bt).
exact(conj(conj X Obs)Bt).
Qed.
End Qz2eee.

Module Qz2eef.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd Qzfa6 Qz248 Qz1e Qz2091 Qz30f Qz1d0 Qz279 Qzf Qzf85 Qz2092 Qz2090.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Import Qz2ef Qzb Qzfa9 ReachKey Qzf9c Qz986 Qzf81 Qzf9e Qz208f Qz1f46 Qza1 Qza0 Qz136 Qz9b Qz1e3 Qz1dd.
End Qz2eef.

Module Qz2ef0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz226a Qzfa9 Qzd77 Qzd Qzb Qzfa6 Qzfa5 Qzfa2 Qz197 Qz248 Qz136 Qz11e8 Qz11a8 Qz11d5 Qz459 Qz509 Qz11ca Qz1e Qz11e9 Qzf9d Qzfa4 Qzfa8 Qz1d51 Qz11d3 Qz30f Qz1d0 Qzf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz238a Qz822 Qz2ef Qz1e3 Qz1dd Qz986 Qzf9e Qza1 Qz2eef Qz1cf4 Qz2389.
Lemma delegated_gate_word (g x:S) val ev:
mapped g ->priced_address g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key) ->
reached delegation_gate g delegated_warm x ->exists key,has_word x(strlit "code_address")key.
Proof.
intros M Priced Dl Project At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold delegation_gate in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>
cbn[eval]in Eq;rewrite Dl in Eq;
destruct Priced as[(other & ->)|(key & fee & R & Rel)];
[injection Eq as <-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as <-]
end.
- change(reached panLang.Skip g delegated_warm x)in Tail.
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(? & ? & Impossible & _)];[discriminate Bad|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g delegated_warm x)in Tail.
destruct(charge_site g x delegated_warm M Tail eq_refl)as(_ & Run).

destruct(returning_local_call g x None _ _ Run)as(b & ls & sh & ret & u & _ & _ & _ & Loc).
exists key;unfold has_word;rewrite Loc;exact Word.
Qed.

Lemma delegated_binding_word op (mid x:S) val ev:
(op=244 \/op=250) ->mapped mid ->priced_address mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(lookup_tail op)) mid delegated_warm x ->exists key,has_word x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & u & E & R)];[discriminate Bad|].
inversion E;subst.
- refine(delegated_gate_word g x val ev M (priced_address_data mid g ev val eq_refl Placed) Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as <- end;apply bind_same.
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>pose proof(mapped_preserved _ _ _ _ Run (M:mapped g))as Mu end.
destruct(only_binding _ _ _ _ (proj1(proj2(binding_checks op Op))) Mu R eq_refl)as(Bad & _).
destruct Op as[->| ->];discriminate Bad.
Qed.
End Qz2ef0.

Module Qz2ef1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qza01 Qzd Qzf Qz1e Qz136 Qzd81 Qzaf Qz9b Qz466 Qz259.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz208d Qz1f41 Qz1f45 Qz1ccc Qz258 Qz4a1 Qz11ae Qz1d85 Qz468 Qz7aa.
Local Abbreviation gc:=(function_body guestFn_get_code).

Lemma code_read_frame_keys {F}(x z:state 64 F) r:panSem.code x=guest_table ->evaluate(gc,x)=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];
try match goal with|- FLOOKUP _ ?k=_=>exact(full_globals_sound k _(preserves_key_sound k 16)(gc)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.





Theorem code_read_light {F}(s t o:state 64 F) ev rec ret bs pl rows n bo arr tx log builder msg fence first:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(gc,s)=(Some(panSem.Return ret),t) ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros buf RM Lo Hi M B Run Fe Gap (Banks & Buffer).
destruct(executing_scratch_ptr s ev rec (proj1 Banks))as(sp & _ & L & H).
refine(high_keys_banks o s t ev rec Fe Gap(code_read_frame_keys s t _ (proj1 M) Run) _ Banks Buffer).
intros a A;apply(runtime_get_code_high s t bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi M B Run).
change(scratchStart<=w2n a);lia.
Qed.

Lemma gc_safe:directly_safe gc.
Proof. unfold directly_safe,local_global_check;intros k I;cbn[arena_fields map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma gc_complete:complete_pairs gc=true.
Proof. vm_compute;reflexivity. Qed.
End Qz2ef1.

Module Qz2ef2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qza01 Qzd Qzf Qz1e Qz136 Qzd81 Qzaf Qz9b Qz466 Qz259.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz208d Qz1f41 Qz1f45 Qz1ccc Qz258 Qz4a1 Qz11ae Qz1d85 Qz468 Qz7aa.

Import SourceSemantics.
Import Qz2ef1 Qz1f44 Qz1f46 Qz15 Qz7ca Qz45e Qz1170 Qze13 Qzb Qz11a8 Qz26 Qz2ef Qz1e3 Qz1d0 Qz1d87 Qza0 Qzf2c Qz1cd0 Qz95b Qz2249 Qz1e2 Qz1d90 Qza27 Qz11ca.


Import Qz2250 Qz1177 Qz11a3 Qza1.
Lemma lookup_indexes_frame {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
state_frame y=state_frame x ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E H;exact(lookup_indexes_data x y _ _ _ _ _ _ _ _ _ _ _ _ H (f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)).
Qed.

Theorem local_ext_indexes input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd77.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
lookup_indexes ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(lookup_indexes_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as (Rm & Cache & Idx).
pose proof(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1e3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia) Sponge Rm Cache Idx Order eq_refl
(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl) Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(lookup_indexes_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(lookup_indexes_frame last1 ef _ _ _ _ _ _ _ _ _ _ _ _ Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
pose proof(lookup_indexes_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as (RM2 & C2 & I2).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

destruct(runtime_get_code_tables en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Rz & Cz).
pose proof(runtime_get_code_read_indexes en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 I2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz.
apply(lookup_indexes_frame last2 last1 _ _ _ _ _ _ _ _ _ _ _ _ Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
apply(lookup_indexes_frame u2 last2 _ _ _ _ _ _ _ _ _ _ _ _ (direct_return_frame _ _ _ _ Tail2)).
exact(lookup_indexes_frame z2 u2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Rz(conj Cz Iz))).
Qed.
End Qz2ef2.

Module Qz2ef3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qza01 Qzd Qzf Qz1e Qz136 Qzd81 Qzaf Qz9b Qz466 Qz259.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz208d Qz1f41 Qz1f45 Qz1ccc Qz258 Qz4a1 Qz11ae Qz1d85 Qz468 Qz7aa.

Import SourceSemantics.
Import Qz2ef1 Qz1f44 Qz1f46 Qz15 Qz7ca Qz45e Qz1170 Qze13 Qzb Qz11a8 Qz26 Qz2ef Qz1e3 Qz1d0 Qz1d87 Qza0 Qzf2c Qz1cd0 Qz95b Qz2249 Qz1e2 Qz1d90 Qza27 Qz11ca.

Import Qz12c Qz96.
Theorem light_ext_code_target input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd77.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
qbb o ev rec ef /\gas_cell ef ev 112=gas_cell ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(qbb_frame o ex en ev rec eq_refl Ix)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(exact(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).

pose proof(get_account_light input ctxt s0 k en z o ev rec v1 sp lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1e3.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Fe Gap RMen target Kp Kaddr Spen SpLo SpRec Ien)as Iz.
pose proof(proj1(account_records_effect input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1e3.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(qbb_frame o z u1 ev rec eq_refl Iz)as I1.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
pose proof Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:w2n(ev+n2w 112)%w=w2n ev+112)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ptr:gas_cell z ev 112=gas_cell ex ev 112).
{ exact(get_account_high_k input ctxt s0 k en z v1 (ev+n2w 112)%w sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1e3.reached_trans _ _ _ _ _ _ At In) RMen target Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia)). }
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
pose proof(qbb_frame o u1 en2 ev rec eq_refl I1)as Ien2.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(code_read_light en2 z2 o ev rec v2 bs pl rows n bo arr tx log builder msg fence first RM2(proj1 Order)(proj2 Order)
Me2 Sk Body2 Fe Gap Ien2)as Iz2.

lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
split.
2:{ unfold gas_cell;rewrite(f_equal memory Ft1:memory ef=memory last1),(f_equal memory Ft2:memory last1=memory last2),
(f_equal memory (direct_return_frame _ _ _ _ Tail2):memory last2=memory u2).
exact(eq_trans(runtime_get_code_high en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order) Me2 Sk Body2 (ev+n2w 112)%w ltac:(change(w2n heap_limit)with scratchStart;lia))Ptr). }
apply(qbb_frame o last1 ef ev rec Ft1).
apply(qbb_frame o last2 last1 ev rec Ft2).
exact(qbb_frame o u2 last2 ev rec(direct_return_frame _ _ _ _ Tail2)(qbb_frame o z2 u2 ev rec eq_refl Iz2)).
Qed.

Theorem light_ext_code input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd77.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
qbb o ev rec ef.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
exact(proj1(light_ext_code_target input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run)).
Qed.
End Qz2ef3.

Module Qz2ef4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qza01 Qzd Qzf Qz1e Qz136 Qzd81 Qzaf Qz9b Qz466 Qz259.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz208d Qz1f41 Qz1f45 Qz1ccc Qz258 Qz4a1 Qz11ae Qz1d85 Qz468 Qz7aa.

Import SourceSemantics.
Import Qz2ef1 Qz1f44 Qz1f46 Qz15 Qz7ca Qz45e Qz1170 Qze13 Qzb Qz11a8 Qz26 Qz2ef Qz1e3 Qz1d0 Qz1d87 Qza0 Qzf2c Qz1cd0 Qz95b Qz2249 Qz1e2 Qz1d90 Qza27 Qz11ca.


Import Qz2ef3 Qz2270 Qz1f40 Qzdfe Qz1a0 Qzfa2 Qze93 Qz49e Qz483 Qza1.
Local Abbreviation ec:=(function_body guestFn_ext_code_of).
Lemma ec_safe:directly_safe ec.
Proof. unfold directly_safe,local_global_check;intros k I;cbn[arena_fields map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma ec_complete:complete_pairs ec=true.
Proof. vm_compute;reflexivity. Qed.
Lemma price_error_free {F}:@avoids_evm_error F cost_program.
Proof.
apply(evm_error_free_sound dispatch_nonfee (@no_dispatch_nonfee_error F)).
vm_compute;reflexivity.
Qed.

Lemma fresh_light {F}(x y o:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->fresh_step x y ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap (hp & stop & HF & G & Hi) (Banks & Buffer & fp0 & fp & sp & (Hp & Fp & Sp) & L & H & A & B & C & Al & Af & As0).
pose proof(table_heap_before _ _ _ _ HF)as Hb;unfold heap_ptr_at in Hb;rewrite Hp in Hb;injection Hb as <-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(executing_scratch_ptr x ev rec(proj1 Banks))as(ptr & _ & Lo & Hr).
destruct(high_keys_banks o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W & Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(table_heap_after _ _ _ _ HF)|];rewrite (G(strlit "frame_mem_ptr")) by discriminate 1;rewrite (G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(table_heap_span _ _ _ _ HF)as Span;change(w2n heap_limit)with scratchStart in Span.
unfold ordered_arenas;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(table_heap_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.

Import Qz12c Qz96.
Theorem light_price_target input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd77.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(cost_program)ex ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(cost_program,ex)=(Some(panSem.Return v),ef) ->
rjbL o ev rec ef /\gas_cell ef ev 112=gas_cell ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

set(Q:=fun y:state 64 HostMemory.HostMemory=>rjbL o ev rec y /\gas_cell y ev 112=gas_cell ex ev 112).
refine(price_suffix ex ef v Q Mx Run _ (fun x X=>proj2(proj2(proj1 X))) _ _).
- intros x y E _ _ (H & Slot);split;[exact(rjbL_data o x y ev rec E H)|].
unfold gas_cell;rewrite(f_equal (@fst _ _) E:memory y=memory x);exact Slot.
- intros x y Fresh (H & Slot);split;[exact(fresh_light x y o ev rec Fe Gap Fresh H)|].
destruct Fresh as(_ & _ & _ & _ & Hi).
rewrite <-Slot;unfold gas_cell;apply Hi.
pose proof Fe as(Base & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached cost_program ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(light_ext_code_target input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data o ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as((W & Buf) & Slot).
split;[|exact Slot].
exact(conj W(conj Buf(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Qz2ef4.

Module Qz2ef5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qza01 Qzd Qzf Qz1e Qz136 Qzd81 Qzaf Qz9b Qz466 Qz259.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz208d Qz1f41 Qz1f45 Qz1ccc Qz258 Qz4a1 Qz11ae Qz1d85 Qz468 Qz7aa.

Import SourceSemantics.
Import Qz2ef1 Qz1f44 Qz1f46 Qz15 Qz7ca Qz45e Qz1170 Qze13 Qzb Qz11a8 Qz26 Qz2ef Qz1e3 Qz1d0 Qz1d87 Qza0 Qzf2c Qz1cd0 Qz95b Qz2249 Qz1e2 Qz1d90 Qza27 Qz11ca.


Import Qz2ef3 Qz2270 Qz1f40 Qzdfe Qz1a0 Qzfa2 Qze93 Qz49e Qz483 Qza1.

Import Qz2ef4 Qz489 Qz200 Qz24e Qz30f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Definition code_read_seed(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first /\
read_indexes en bs tx /\has_word en(strlit "addr")target /\lookup_key en bs tx target.

Import Qz12c.
Definition launch_target (o:S) ev rec(x:S):=rjbL o ev rec x /\gas_cell x ev 112=gas_cell o ev 112.
Lemma light_read_anch_target input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
Qz1d0.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL o ev rec z /\gas_cell z ev 112=gas_cell x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Floor & Order & RM & Idx & Addr & Key).
destruct Enter as(vs & _ & Found & _).
assert(C:panSem.code x=guest_table)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ destruct(light_ext_code_target input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap (conj(proj1 Ien)(proj1(proj2 Ien))) RM Idx Order Addr Key Body)as((Bz & Pz) & Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I Lz(proj2(proj2 Ien))))).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ destruct(light_price_target input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q & Slot).
exact(conj Q Slot).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(price_error_free en z ex C Body).
Qed.

Lemma light_read_anch input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(light_read_anch_target input ctxt s0 k lower a u e o ev rec mark body site f args
D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End Qz2ef5.

Module Qz2ef6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz226a Qzfa9 Qzd77 Qzd Qzb Qzfa6 Qzfa5 Qzfa2 Qz197 Qz248 Qz136 Qz11e8 Qz11a8 Qz11d5 Qz459 Qz509 Qz11ca Qz1e Qz11e9 Qzf9d Qzfa4 Qzfa8 Qz1d51 Qz11d3 Qz30f Qz1d0 Qzf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz238a Qz822 Qz2ef Qz1e3 Qz1dd Qz986 Qzf9e Qza0 Qza1 Qz2ef0 Qz2eef Qz1e2 Qzf81 Qzf85 Qz1cf4 Qz2389.


Import Qz26 Qz9b Qz2ef2 Qz7ca Qz45e Qze13 Qz11cd Qz15 Qz95b.
Import SourceSemantics.
Import extra.

Lemma local_price_indexes input ctxt s0 k s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start cost_program s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock t ->w2n sponge_frontier<=w2n bs ->
let P:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
P s ->storage_key_order bs tx ->has_word s(strlit "addr")addr ->w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->
evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->P t /\priced_lookup_key t bs tx ret.
Proof.
intros D start Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(priced_lookup_indexes s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in * end.
assert(Reach:reached cost_program s(function_body guestFn_ext_code_of)u).
{ change cost_program with (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run Call)as T.
exact(local_ext_indexes input ctxt s0 k u z val lower bs pl rows n bo arr tx log builder msg fence first addr D
(reached_trans _ _ _ _ _ _ Site Reach)U P ltac:(lia)Floor
(lookup_indexes_data s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl)Order eq_refl(or_introl(conj High Fit))Call).
Qed.
End Qz2ef6.

Module Qz2ef7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz226a Qzfa9 Qzd77 Qzd Qzb Qzfa6 Qzfa5 Qzfa2 Qz197 Qz248 Qz136 Qz11e8 Qz11a8 Qz11d5 Qz459 Qz509 Qz11ca Qz1e Qz11e9 Qzf9d Qzfa4 Qzfa8 Qz1d51 Qz11d3 Qz30f Qz1d0 Qzf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz238a Qz822 Qz2ef Qz1e3 Qz1dd Qz986 Qzf9e Qza0 Qza1 Qz2ef0 Qz2eef Qz1e2 Qzf81 Qzf85 Qz1cf4 Qz2389.


Import Qz26 Qz9b Qz2ef2 Qz7ca Qz45e Qze13 Qz11cd Qz15 Qz95b.
Import SourceSemantics.
Import extra.


Import Qzd81 Qz2ef5 Qz2ef6.

Definition fixed_read_seed (en:S)bs pl rows n bo arr tx log builder msg fence first:=
exists key,w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first /\
has_word en(strlit "addr")key /\lookup_key en bs tx key.

Lemma forget_read_seed en bs pl rows n bo arr tx log builder msg fence first:
fixed_read_seed en bs pl rows n bo arr tx log builder msg fence first ->code_read_seed en.
Proof.
intros(key & Low & Order & (R & _ & I) & Rest).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
exact(conj Low(conj Order(conj R(conj I Rest)))).
Qed.

Lemma fixed_read_seed_var (x:S) bs pl rows n bo arr tx log builder msg fence first name key p ls rt:
mapped x ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
has_word x name key ->lookup_key x bs tx key ->
Qz1d0.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Floor Order Ix Word Key (vs & Args & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists key;refine(conj Floor(conj Order(conj _ (conj eq_refl _)))).
- lazymatch goal with |-lookup_indexes ?en _ _ _ _ _ _ _ _ _ _ _ _ =>exact(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) end.
- lazymatch goal with |-lookup_key ?en _ _ _ =>exact(lookup_key_data x en _ _ _ Key eq_refl eq_refl eq_refl) end.
Qed.




Definition ext_marker(q:prog 64):=match q with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")|_=>false end.
Example ext_closed:forallb(excluded_entry ext_marker price_leaf_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example gate_no_ext:excludes_site ext_marker price_leaf_safe delegation_gate=true.
Proof. vm_compute;reflexivity. Qed.

Lemma fixed_light_after_price op (mid x:S) val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=244 \/op=250) ->mapped mid ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
message_setup_state mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes mid bs pl rows n bo arr tx log builder msg fence first ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(lookup_tail op)) mid site x ->calls_here site(strlit "ext_code_of")args ->
Qz1d0.entry_call x(strlit "ext_code_of")args p ls rt ->fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply bind_same. }
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & u & E & R)];[discriminate Mark|].
inversion E;subst.
- pose proof(excluded_reach _ _ ext_closed _ _ _ _ (proj1(M:mapped g)) gate_no_ext R)as No.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(mapped_preserved _ _ _ _ Gate (M:mapped g))as Mu.
destruct(only_binding _ _ _ _ (proj1(proj2(binding_checks op Op))) Mu R Mark)as(-> & ->).
destruct(priced_gate_lookup_indexes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl)
(message_setup_same mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(lookup_indexes_data mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(priced_lookup_key_data mid g _ _ _ Pr eq_refl eq_refl eq_refl)(priced_address_data mid g _ _ eq_refl Placed) Dl (Project 1) Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
rewrite(handler_code_binding op Op)in Here;destruct Here as(_ & <-).
refine(fixed_read_seed_var u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold has_word;rewrite Loc;exact(Project flag key fee Form).
Qed.
End Qz2ef7.

Module Qz2ef8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz226a Qzfa9 Qzd77 Qzd Qzb Qzfa6 Qzfa5 Qzfa2 Qz197 Qz248 Qz136 Qz11e8 Qz11a8 Qz11d5 Qz459 Qz509 Qz11ca Qz1e Qz11e9 Qzf9d Qzfa4 Qzfa8 Qz1d51 Qz11d3 Qz30f Qz1d0 Qzf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz238a Qz822 Qz2ef Qz1e3 Qz1dd Qz986 Qzf9e Qza0 Qza1 Qz2ef0 Qz2eef Qz1e2 Qzf81 Qzf85 Qz1cf4 Qz2389.


Import Qz26 Qz9b Qz2ef2 Qz7ca Qz45e Qze13 Qz11cd Qz15 Qz95b.
Import SourceSemantics Parameters.
Import extra.


Import Qzd81 Qz2ef5 Qz2ef6.


Import Qz2ef7 Qz96 Qz1f46 Qz30c.
End Qz2ef8.

Module Qz2ef9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz226a Qzfa9 Qzd77 Qzd Qzb Qzfa6 Qzfa5 Qzfa2 Qz197 Qz248 Qz136 Qz11e8 Qz11a8 Qz11d5 Qz459 Qz509 Qz11ca Qz1e Qz11e9 Qzf9d Qzfa4 Qzfa8 Qz1d51 Qz11d3 Qz30f Qz1d0 Qzf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz238a Qz822 Qz2ef Qz1e3 Qz1dd Qz986 Qzf9e Qza0 Qza1 Qz2ef0 Qz2eef Qz1e2 Qzf81 Qzf85 Qz1cf4 Qz2389.


Import Qz26 Qz9b Qz2ef2 Qz7ca Qz45e Qze13 Qz11cd Qz15 Qz95b.
Import SourceSemantics Parameters.
Import extra.


Import Qzd81 Qz2ef5 Qz2ef6.


Import Qz2ef7 Qz96 Qz1f46 Qz30c.

Import Qz2ef8 Qz2092 Qz279 Qz2093 Qz11e8 Qz157f.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=masked_operand_name op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(masked_operand_name op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Definition wrong_price op(q:prog 64):=match q with
|panLang.Call _ f _=>bool_decide(f=strlit "calculate_delegation_cost")
|panLang.DecCall _ _ f args _=>bool_decide(f=strlit "calculate_delegation_cost") &&negb(priced_arg op args)
|_=>false end.
Example price_shapes op:(op=244 \/op=250) ->
forallb(excluded_entry(wrong_price op)outside_price)(functions guestAst)=true /\
excludes_site(wrong_price op)outside_price(started_prefix(function_body(launch_fn op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End Qz2ef9.

Module Qz2efa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz226a Qzfa9 Qzd77 Qzd Qzb Qzfa6 Qzfa5 Qzfa2 Qz197 Qz248 Qz136 Qz11e8 Qz11a8 Qz11d5 Qz459 Qz509 Qz11ca Qz1e Qz11e9 Qzf9d Qzfa4 Qzfa8 Qz1d51 Qz11d3 Qz30f Qz1d0 Qzf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz238a Qz822 Qz2ef Qz1e3 Qz1dd Qz986 Qzf9e Qza0 Qza1 Qz2ef0 Qz2eef Qz1e2 Qzf81 Qzf85 Qz1cf4 Qz2389.


Import Qz26 Qz9b Qz2ef2 Qz7ca Qz45e Qze13 Qz11cd Qz15 Qz95b.
Import SourceSemantics Parameters.
Import extra.


Import Qzd81 Qz2ef5 Qz2ef6.


Import Qz2ef7 Qz96 Qz1f46 Qz30c.

Import Qz2ef8 Qz2092 Qz279 Qz2093 Qz11e8 Qz157f.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=masked_operand_name op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(masked_operand_name op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import Qz2ef9 Qz1f40 Qz489 Qz200 Qz209b Qz13e3 Qzaf Qzf1f Qz1ae9 Qz2da Qz95b.

Lemma handler_setup_writer f:member_name setup_writers f=true ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->
f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost".
Proof.
intros M A B;apply member_name_in in M;cbn[setup_writers map List.In]in M.
destruct M as[<-|[<-|[<-|[<-|[]]]]];auto;contradiction.
Qed.

Definition handler_lookup_layout (a:S)bs pl rows n bo arr tx log builder msg fence first:=
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\lookup_handles a bs pl rows n bo arr tx log builder msg fence first.
End Qz2efa.

Module Qz2efb.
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
Import Qz1d87 Qz21ff Qz227f Qz2298 Qz2236 Qz2235 Qz2246 Qz24e1 Qz24e0 Qz24e2 Qz2448 Qz1f6b Qz12c Qzd Qz45e Qz200 Qz1b20 Qzd9f Qz2eed Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz1d0 Qz1e3 Qzf Qz1197 Qz1029 Qz15 Qz1a0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem indexed_destruct_recipient input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz15.entry_call boot main start ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res Run.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(proj1(readable_destruct_after_move input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal _ Run)).
intros h site f args x body ls rt v z Hit Eq Name At Here Hx Rx En Call Bound.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
assert(G:globals h=globals s)by exact(f_equal (@globals 64 _)Eq).
assert(Eh:active_child h ev)by(unfold active_child;rewrite G;exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(reserved_emit_layout s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
pose proof(readable_emit_prefix_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time
Init Journal At Here)as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _ (or_introl eq_refl)) hp Ptr)as(top & _ & _ & Words).
pose proof(emit_layout_coverage s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(Ph:heap_ptr_at h hp)by(unfold heap_ptr_at;rewrite G;exact Ptr).
destruct(destruct_emit_call input ctxt initial k h x z hp ev tx msg site args body ls rt v D
(reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post & Keep).
exact(conj Post(call_records_trans s x z tx msg Rx Keep)).
- destruct(indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(_ & Cov & Cells).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr Msg Tx Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(Post & Keep & _).
exact(conj Post(call_records_trans s x z tx msg Rx Keep)).
Qed.
End Qz2efb.

Module Qz2efc.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qzf1f Qzc45 Qz769 Qzd81 Qzf20 Qza12 Qz848 Qz1a0 Qz1606.
Open Scope N_scope.

Lemma receipt_warm_rows {F}(s:state 64 F) ev old msg left right:
child_message_links s ev old ->child_message_links s ev msg ->
List.Forall2(represents_block_row s old)message_access_rows left ->
List.Forall2(represents_block_row s msg)message_access_rows right ->
List.Forall2(represents_block_row s msg)message_access_rows left.
Proof.
intros(A & B)(C & D) X Y.
assert(E:forall spec,List.In spec message_access_rows ->
load_table(memory s)old(record_offset spec)=load_table(memory s)msg(record_offset spec)).
{ intros spec [<-|[<-|[]]];[exact(eq_trans(eq_sym A)C)|exact(eq_trans(eq_sym B)D)]. }
revert right Y E;induction X as[|spec item rest items H T IH];intros right Y E;[constructor|].
inversion Y as[|spec' other rest' others K U];subst.
destruct H as(P & Width & Stride).
pose proof(proj1 K)as V.
assert(Same:table_address item=table_address other).
{ rewrite <-(slot_load _ _ _ _ P),<-(slot_load _ _ _ _ V);exact(E spec(or_introl eq_refl)). }
constructor.
- split;[now rewrite Same|exact(conj Width Stride)].
- exact(IH _ U(fun a I=>E a(or_intror I))).
Qed.

Lemma receipt_owns_rebase {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first old f low owns:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev old ->child_message_links s ev msg ->
runtime_tables_owning s bs tx old f low owns ->runtime_tables_owning s bs tx msg fence first owns.
Proof.
intros(hp & _ & _ & warm & Ptr & _ & _ & _ & Lower & Middle & Upper & End & _ & _ & _ & _ & W & _)
Old New (h & os & fs & ws & H & A & Max & Fit & _ & _ & _ & _ & Bs & Ts & O & R & V & Rest).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
exists h,os,fs,ws.
refine(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj Bs(conj Ts(conj O(conj R(conj _ Rest))))))))))))).
exact(receipt_warm_rows s ev old msg ws warm Old New V W).
Qed.
End Qz2efc.

Module Qz2efd.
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
Import Qz2448 Qzf1f Qz12c Qz1b30 Qz200 Qz26 Qz2eee Qz2efa Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qz2efb Qz2efc Qz1b21 Qzf Qz15.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition destruct_floors {F}(s:state 64 F) ev (msg:word 64):=
(forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,relocated_segment s ev b len ->w2n msg+176<=w2n b).

Theorem destruct_root_recipient input ctxt s0 k (s t:S) ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->destruct_floors s ev msg ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros D start U P Site Fetch Run Time (Floor & Order & Handles) Links Target Journal
(root & stack & tail & l & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(Nest & (X & (owns & R & Own) & Obs) & (Startup & _ & Access & Old) & _) &
_ & (R0 & Reads & Fields & Linked) & _ & Res & _) (LogFloor & PacketFloor).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(receipt_owns_rebase s ev bs pl rows n bo arr tx log builder msg fence first old f low)as Change.
(* This observation concerns the active recipient only. Forget the
    suspended packets before applying the existing dispatch theorem. *)
destruct(nested_frame_geometry _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Active:xinv ev rec [] l s).
{ destruct X as(Stack & (Packet & _) & Bank & Header).
refine(conj Stack(conj (conj Packet(conj _ _))(conj Bank Header))).
- intros p r Bad;inversion Bad.
- intros tab stride Htab Hstride Small p r base len Bad;inversion Bad. }
refine(indexed_destruct_recipient input ctxt s0 k frame_dispatch_call s s t rec [] ev rec [] l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P (path_mapped _ _ _ _ M Site) (reached_root _ _) Fetch _ Target Order Floor
ltac:(rewrite Run;exact Time) (conj Tables(conj Reads(conj Fields Linked))) Journal _ Run).
- refine(conj (single_frame ev rec Fe Gap)(conj(conj Active(conj _ Obs))(conj(conj Startup(conj Tables(conj Access Links))) Handles))).
exists owns;split;[exact(Change owns Tables Old Links R)|].
intros p r In base len Rel.
destruct In as[Eq|Bad];[injection Eq as <- <-|inversion Bad].
exact(conj(proj1(Own ev rec (or_introl eq_refl) base len Rel))(PacketFloor base len Rel)).
- intros h data cap Slot Data Size Limit Low.
destruct(Res h data cap Slot Data Size Limit Low)as(_ & other & Ro & Saved).
split;[exact(LogFloor h data Slot Data Low)|].
exists other;exact(conj(Change other Tables Old Links Ro)Saved).
Qed.
End Qz2efd.

Module Qz2efe.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e80 Qz1e81 Qz1dcb Qz9af Qz9b0 Qz342 Qz15 Qz1dd Qz1d0 Qz1e Qzd Qzf Qz30f Qza01 Qz45f Qz26 Qzd81 Qz9b Qz1197 Qze13 Qz1518 Qz17c4 Qz1ec8 Qz310 Qz118f Qz2ef Qz1e3.
Import Qz17be Qza0 Qza1.
Import Qz2286 Qz2419 Qz2448 Qz1719 Qz1bc4 Qz1ed1 Qzb Qz200 Qz84f Qzd6e Qz257 Qzd6c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_table_bounds input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d body en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
storage_key_order bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Proof.
intros D start Site Later R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof R as(h & old & fresh & warm & _ & _ & Limit & Positive & Tlo & Fence & Msg & Bound & B & T & _).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & Q & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
destruct(tail_transaction_floor input ctxt s0 k st _ en bs tx D Visit Path B T Positive)as(j & Low & High & Name).
destruct journal_globals_fixed as((Stable & JK) & (Fixed & CK)).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(initialized_tail_journal start st M (Qz45f.declaration_base _ _ _ D) Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ en D Site Later)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(block_key_above_record bs ltac:(lia)).
split;[split;lia|]. split;[exact K|]. split;[lia|]. split;[exact High|].
rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.

Theorem indexed_commit_high input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_modify_state_commit) en ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "addr")addr ->readable_key bs tx msg fence first en addr ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros D start Site Path (R & Ix & Fields & Links) J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(dispatch_table_bounds input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order & K & Before & After & Cap).
destruct Key as[Sep|Created].
- assert(Range:separated_account_commit_key tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(commit_with_message en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New & Index & Floor & All & High & _).
exact(conj(conj New(conj Index(conj Floor All)))High).
- destruct(creation_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New & Index & Floor & All & _ & High & _).
exact(conj(conj New(conj Index(conj Floor All)))High).
Qed.
End Qz2efe.

Module Qz2eff.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2291 Qz22cc Qz228d Qzd Qz2efe Qz200 Qz1e Qz1d0 Qz1ecf Qzf Qz819 Qz1197 Qz15.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.

Theorem child_indexed_destroy input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first ca ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d (function_body guestFn_destroy_storage)en ->
mapped en ->indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
evaluate(function_body guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first /\
created_key t bs tx msg fence first ca /\transfer_step en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path M (R & Ix & Order & Links) Key J Run.
destruct(dispatch_table_bounds input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(SK & K & Before & After & Cap).
pose proof(covered_destroy_storage en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(returning_indexed_storage_clear_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as(T & I & F & A & High & Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(created_key_keep en t bs tx msg fence first ca (fun owns H=>proj1(proj2 Step owns H)) Key).
Qed.
End Qz2eff.
