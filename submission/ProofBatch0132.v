From Candidate Require Import ProofBatch0119 ProofBatch0088 ProofBatch0069 ProofBatch0053 ProofBatch0018 ProofBatch0034 ProofBatch0026 ProofBatch0001 ProofBatch0046 ProofBatch0000 ProofBatch0060 ProofBatch0058 ProofBatch0042 ProofBatch0014 ProofBatch0131 ProofBatch0015 ProofBatch0013 ProofBatch0055 ProofBatch0047 ProofBatch0043 ProofBatch0054 ProofBatch0037 ProofBatch0009 ProofBatch0074 ProofBatch0004 ProofBatch0045 ProofBatch0006 ProofBatch0023 ProofBatch0005 ProofBatch0024 ProofBatch0056 ProofBatch0036 ProofBatch0057 ProofBatch0062 ProofBatch0044 ProofBatch0030 ProofBatch0061 ProofBatch0077 ProofBatch0059 ProofBatch0022 ProofBatch0095 ProofBatch0038 ProofBatch0029 ProofBatch0075 ProofBatch0084 ProofBatch0102 ProofBatch0078 ProofBatch0052 ProofBatch0118 ProofBatch0073 ProofBatch0125 ProofBatch0081 ProofBatch0111 ProofBatch0089 ProofBatch0117 ProofBatch0106 ProofBatch0016 ProofBatch0080 ProofBatch0076 ProofBatch0091 ProofBatch0033 ProofBatch0065 ProofBatch0068 ProofBatch0051 ProofBatch0067 ProofBatch0092 ProofBatch0124 ProofBatch0105 ProofBatch0112 ProofBatch0063 ProofBatch0110 ProofBatch0129 ProofBatch0114 ProofBatch0066 ProofBatch0104 ProofBatch0079 ProofBatch0130 ProofBatch0094 ProofBatch0070 ProofBatch0116 ProofBatch0103 ProofBatch0021 ProofBatch0087 ProofBatch0012 ProofBatch0025 ProofBatch0049 ProofBatch0035 ProofBatch0048 ProofBatch0039 ProofBatch0050 ProofBatch0040 ProofBatch0027 ProofBatch0072 ProofBatch0115 ProofBatch0071 ProofBatch0113 ProofBatch0020 ProofBatch0093 ProofBatch0099 ProofBatch0122 ProofBatch0121 ProofBatch0082 ProofBatch0120 ProofBatch0097 ProofBatch0096 ProofBatch0127 ProofBatch0128 ProofBatch0126 ProofBatch0086 ProofBatch0098 ProofBatch0083 ProofBatch0085 ProofBatch0041 ProofBatch0100 ProofBatch0064 ProofBatch0101 ProofBatch0123 ProofBatch0019 ProofBatch0108 ProofBatch0007 ProofBatch0109 ProofBatch0011.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Stdlib Require List Relations ZArith.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz3480.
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
Import Qz1e81 Qz1518 Qzd6e Qz257 Qz45f Qz342 Qz26 Qz9b0 Qz1e Qz10d5 Qzff9 Qz7ca Qz1dd Qz1d0 Qz347f Qz347b Qz1e3 Qzf Qz15 Qz2e61 Qz1e2.
Import Qz9fa Qz9af Qzd02 Qz1b8 Qze13 Qza01 Qz84f Qzd77 Qzd81 Qzd6c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import SourceSemantics Parameters.
Definition credit_clear_journal {F}(s:state 64 F) bo:=
exists bs pl rows n arr tx log buf msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\ w2n log+journal_bytes<=w2n bo /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
storage_key_order bs tx /\FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) /\
w2n(block_key_address bs)+64<=w2n bo.

Theorem settlement_journal input ctxt s0 k en bo lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
forall p u word,reached tx_body en p u ->joint_credit bo word u ->
credit_clear_journal u bo.
Proof.
intros D start U P Root Time Bo p u word Visit (Group & Slot).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain _ _ _ D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(observed_block_allocation _ _ start en lower ProofBatch0119.Qz2e61.transaction_output_observer M B U P
Root Time)as(other & init & Name & Init & Ptr & To);rewrite Bo in Name;injection Name as <-.
destruct(journal_before_block_output start init bo M B Init Ptr)as(key & j & KeyLo & Below & Stable).
destruct(Stable _ _ (reached_trans _ _ _ _ _ _ To Visit))as(J & Capacity & _).
destruct Group as(bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & Journal & Tables).
pose proof Tables as(hp & old & fresh & warm & H & A & Cap & Pos & X & Y & Z & Top & Bs & Ts & _).
rewrite Journal in J;injection J as <-.
destruct output_workspace_checks as(_ & _ & _ & Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad Init)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub (reached_trans _ _ _ _ _ _ To Visit))as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D Reach Full Bs Ts Pos)as(otherlog & Lo & Hi & Entry).
pose proof(path_code _ _ (proj1 M) _ _ Reach)as Cs.
pose proof(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ Cs
(proj1(proj1 journal_globals_fixed)) Full))as StableJ.
rewrite Journal,Entry in StableJ;injection StableJ as <-.
pose proof(block_key_above_record bs ltac:(lia))as StartKey.
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(base & BG & Sk).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & StableKey & Keeps & _).
exists base,pl,rows,n,arr,tx,log,buf,msg,fence,first.
refine(conj Tables(conj _(conj Hi(conj Below(conj Journal(conj Capacity(conj (conj StartKey _) (conj _ _))))))));try lia.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs StableKey Full));exact Sk.
Qed.
End Qz3480.

Module Qz3481.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd80 Qz505 Qz12c Qzd Qz17be Qz17c4 Qzb Qz248 Qz1b8 Qz96 Qz1e Qz957 Qzd5 Qz959 Qz2ef Qz95a Qza0 Qza1 Qz1dd Qz30f Qzec4 Qz1d0 Qz489 Qzd81 Qz1188 Qzf Qz819 Qza12 Qza01 Qz84f Qz848 Qz1a0 Qz1e2 Qz89e Qz9b.

Import Qz2e6a Qz2e68 Qz2e69 Qz257 Qzf12 Qze01 Qz3c6.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).

Example clear_record_checks:
forallb(entry_ok(strlit "ts")edit_child)(functions guestAst)=true /\
keeps_key(strlit "ts")edit_child clear_storage=true /\
forallb(entry_ok(strlit "sk_buf")edit_child)(functions guestAst)=true /\
keeps_key(strlit "sk_buf")edit_child clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](Qz957.callees clear_storage).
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
End Qz3481.

Module Qz3482.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzd80 Qz12c Qzd Qz17be Qz17c4 Qzb Qzd6c Qz1e Qz2ef Qza0 Qz1d0 Qze00 Qzf12 Qz17ba Qzd81 Qze01 Qz1188 Qz819 Qza12 Qz848 Qz1a0 Qz89e.

Open Scope N_scope.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem credit_mark_output {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
contained_word bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low & Len & Top).
exact(reusable_set_segment s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run bo 72 a
Low ltac:(lia)ltac:(lia)((proj1(apart_as_segments _ _))Apart _ _ Own)
Cell).
Qed.

Theorem credit_delete_output {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n log+journal_bytes<=w2n bo ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
contained_word bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Below Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & Domain & Byte & Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low & Len & Top).
assert(Disjoint:apart_from(fun b len=>b=bo /\len=72)row).
{ intros b len b' len' [-> ->] Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(runtime_delete_writes inside last row next v Ready (proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(apart_cell row bo 72 a Disjoint Cell)).
unfold contained_word in Cell;apply Writes;[left;lia|lia].
Qed.
End Qz3482.

Module Qz3483.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz505 Qz12c Qzd Qz257 Qz17be Qz1ec8 Qz3481 Qz248 Qz1b8 Qzd6c Qz1e Qze13 Qz957 Qz959 Qz95a Qz118f Qz1dd Qz30f Qzec4 Qz1d0 Qz1170 Qza0 Qza1 Qz3482 Qzd81 Qzf Qz819 Qza01 Qz1ece Qz84f Qz118b Qz1e2 Qz1189 Qz89e Qz190b.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).

Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](Qz957.callees clear_storage).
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

Theorem credit_clear_output {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n(block_key_address bs)+64<=w2n bo ->w2n log+journal_bytes<=w2n bo ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
forall a,contained_word bo 72 a ->memory t a=memory en a.
Proof.
intros R Map Ready Reads Floor Links Order Sk Before After Log Cap Buffer Below Run0 a Cell.
set(buf:=block_key_address bs)in *.
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run0)
as[Early|(caller & z0 & last & value & At & Seen0 & Entry & Eval & Exit)].
- exact(f_equal(fun d=>fst d a)Early).
- assert(Key:forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord buf)).
{ intros z Rz;destruct clear_record_checks as(_ & _ & ClosedSk & RootSk).
exact(eq_trans(proj2(reached_keeps_key _ _ ClosedSk _ _ _ _ (proj1 Map)RootSk Rz))Sk). }
set(P:=fun z:state 64 F=>memory z a=memory en a).
assert(Same:forall u v,memory_globals v=memory_globals u ->P u ->P v).
{ intros u v Data Old;unfold P in *;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed & Check).
assert(Prefix:P caller).
{ refine(reached_prefix_sound delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en storage_clear_delete_call caller (proj1 Map)(reached_root _ _)eq_refl At eq_refl).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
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
pose proof Call as(vs & Args & Lookup & Tick).
destruct clear_prefix_decls as(SetDecl & KeyDecl & SetQuiet & KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+ rewrite Code in Lookup;refine(Same u v _ Live).
exact(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup z v out Code Run).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(rv & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
pose proof(proj1(indexed_storage_clear_reached_call en u p (strlit "htab_set") args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
assert(Rz:R z)by exact(runtime_message_tables_same_data u z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
unfold P;rewrite(credit_mark_output en z v bs pl rows n bo arr tx log builder msg fence first rv a Map Rz AtBody Run Cell);exact Live.
+ unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(rv & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(storage_key_range z v buf rv Code (Key z AtBody)
ltac:(pose proof(w2n_lt bo);lia)Run)as(_ & Words).
unfold P;rewrite Words.
* exact Live.
* right;unfold contained_word in Cell;lia. }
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
change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(credit_delete_output en z0 last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Below Seen0 Eval Cell).
change(memory(state_frame z0)a=memory en a);rewrite Entry;exact Prefix.
Qed.
End Qz3483.

Module Qz3484.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz12c Qzd Qz1ecd Qz1ec1 Qz1ec2 Qz1ec8 Qzd6c Qz1e Qze13 Qz118f Qz1170 Qza0 Qza1 Qzd81 Qzf Qz819 Qza01 Qz1ece Qz84f Qz848 Qz118b Qz1189 Qz89e Qz190b.

Import Qz3480 Qz3479 Qz3483 Qz347b Qz96 Qzd77 Qz2ef Qz1ecf Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).


Definition credit_clear_fields {F}(s:state 64 F):=
forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec).

Theorem credit_clear {F}(s t:state 64 F)bo saved ret:
mapped s ->credit_clear_journal s bo ->credit_clear_fields s ->
evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
joint_credit bo saved s ->joint_credit bo saved t.
Proof.
intros M (bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & Tables & Before & After & Gap & J & Cap & Order & Key & Buffer)
Fields Run (Group & Slot).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Fields bs tx Bs Ts)as(Reads & Floor & Links).
pose proof(settlement_floor s bo hp Group Ptr)as Fit.
split.
- exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;split.
+ exact(journal_return s t clear_storage _ log (proj1 M) eq_refl Run J).
+ exact(proj1(returning_indexed_storage_clear s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ret
M Tables Reads Floor Links Order Key Before After J Cap Run)).
- unfold gas_cell;rewrite(credit_clear_output s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ret
M Tables Reads Floor Links Order Key Before After J Cap Buffer Gap Run);[exact Slot|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3484.

Module Qz3485.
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
Import Qz10bb Qz12c Qzd Qz10b8 Qz1e Qz2ef Qz1dd Qz30f Qz1d0 Qz347a Qz347b Qz3479 Qz347e Qz822 Qz1db Qzf Qz1029 Qz1e2.
Import Qz3484.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Definition credit_live {F} bo (s:state 64 F):=settlement_group s bo /\credit_clear_fields s.

Definition joint_credit_leaves {F}(s:state 64 F) bo:=
forall site u args ps sh val last,
lreach message_continuation s site u ->calls_here site(strlit "create_ether")args ->
Qz1d0.entry_call u(strlit "create_ether")args credit_body ps sh ->
let entry:=set_locals ps(dec_clock u) in
evaluate(credit_body,entry)=(Some(panSem.Return val),last) ->
settlement_group entry bo ->credit_clear_fields u ->
joint_credit bo (gas_cell entry bo 32) last /\credit_clear_fields last.

Local Lemma credit_decl:exists pars,FLOOKUP guest_table(strlit "create_ether")=Some(pars,(credit_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem joint_return {F}(s:state 64 F)bo:
mapped s ->joint_credit_leaves s bo ->
forall site u args body ps sh val last,
lreach message_continuation s site u ->calls_here site(strlit "create_ether")args ->
Qz1d0.entry_call u(strlit "create_ether")args body ps sh ->
evaluate(body,set_locals ps(dec_clock u))=(Some(panSem.Return val),last) ->
credit_live bo u ->joint_credit bo (gas_cell u bo 32) last /\credit_clear_fields last.
Proof.
intros M Leaves site u args body ps sh val last Visit Here Enter Run (Group & Fields).
pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof Enter as(xs & _ & L & _).
destruct credit_decl as(pars & Fn).
pose proof(mapped_body u _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ At) Fn L)as ->.
set(entry:=set_locals ps(dec_clock u))in *.
pose proof(settlement_group_same u entry bo eq_refl eq_refl eq_refl Group)as Initial.
exact(Leaves site u args ps sh val last Visit Here Enter Run Initial Fields).
Qed.
End Qz3485.

Module Qz3486.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qz2c1 Qz12c Qz257 Qzb Qz222d Qz1073 Qz342 Qz1064 Qz9f9 Qz220e Qz9af Qz1065 Qzd46 Qz9b0 Qz351 Qz5f9 Qz2209 Qz3b0 Qz102a Qz1dd Qzd55 Qz1d0 Qz1e3 Qzf Qz1841 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The beneficiary points into the input, before the state tables. The
   payload header object itself is built after those tables. *)
Theorem raw_beneficiary_below_block input ctxt s0 k before st raw q t bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start exec_call before ->
reached Qz15.entry_call start header_address_site st ->has_word st(strlit "raw")raw ->
reached exec_call before q t ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
w2n(raw+n2w 32)%w+27<=w2n bs.
Proof.
intros D start At Rst Raw To Name.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0059.Qz1073.header_before_execute as(Unique & Closed & Good & Bad & Outside & Safe).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(p & h2 & Mark & To2 & Path).
pose proof(reached_selected header_bind_mark _ _ _ _ C To2 Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ To2)as Ch.
destruct location_keys_checked as(_ & _ & Names & _).
rewrite (proj2(reached_keeps_key _ _ Names _ _ _ _ Ch
(eq_refl:keeps_key(strlit "bs")after_init_name header_binding=true)
(reached_trans _ _ _ _ _ _ Path To)))in Name.
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C To2)as(u & Site & Route).
destruct(setup_transaction_spans_before_block input ctxt s0 k u D Site)as(si & pl & block & Si0 & O & P & B & Fl0 & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(header_binding_scan_data u h2 pl arr n (path_code _ _ C _ _ Site) P Arr Count ltac:(lia) Route)as(_ & Mem & G & _ & _ & Loc).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k u D Site)
as(i & payload & fin & b & _ & Si1 & Pl1 & _ & _ & Room & Gap & _ & _ & Bg & Limit).
unfold has_word in Si1,Pl1;rewrite Si0 in Si1;injection Si1 as <-;rewrite P in Pl1;injection Pl1 as <-.
rewrite G,Bg in Name;injection Name as <-.
assert(Si:has_word h2(strlit "si")si)by(unfold has_word;rewrite Loc;exact Si0).
assert(Obj:memory h2 si=Word pl)by(rewrite Mem;exact O).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(raw_header_source start st C Rst)as(en3 & si3 & pl3 & raw3 & En3 & Si3 & P3 & R3 & Raw3).
unfold has_word in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(payload_header_binding_entry start en3 C En3)as(h3 & ls3 & rt3 & To3 & Act3 & Eq3).
pose proof(unique_header_binding_state start h3 h2 C To3 To2)as ->.
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ C _ _ To2) Fn Act3 Ar)as(_ & Bd3);subst en3;subst ls3.
unfold has_word in Si3;cbn[set_locals locals]in Si3;injection Si3 as E3;subst si3.
unfold gas_cell in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(header_binding_raw input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' & R' & FrontRaw & G').
rewrite R' in R3;injection R3 as ->.
clear - G' Room Gap Limit;lia.
Qed.
End Qz3486.

Module Qz3487.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd Qzb Qz1c9e Qz342 Qz30f Qz1d0 Qz347a Qz1db Qzf Qz1029.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.
Import extra.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Definition sender_operand:exp 64:=Var Local(strlit "sender").
Definition fee_operand:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)]).
Definition credit_amount name:exp 64:=
panLang.RStruct[RField 1(Var Local(strlit name));RField 2(Var Local(strlit name));
RField 3(Var Local(strlit name));RField 4(Var Local(strlit name))].
Local Example credit_sites:
collect_sites ether_mark message_continuation=
[ether_call[sender_operand;credit_amount "gra"];ether_call[fee_operand;credit_amount "tf"]].
Proof. vm_compute;reflexivity. Qed.

Lemma credit_operand {F}(s:state 64 F) e amt ps sh (P:word 64->Prop):
code s=guest_table ->
Qz1d0.entry_call s(strlit "create_ether")[e;amt]credit_body ps sh ->
(forall key,eval s e=Some(ValWord key) ->P key) ->
exists key,has_word (set_locals ps(dec_clock s))(strlit "addr")key /\P key.
Proof.
intros C (vs & Args & L & _) Provide.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s e)as[v|]eqn:V;[|discriminate Args].
destruct(eval s amt)as[w|]eqn:W;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Test in L;[injection L as Eps Er;subst ps sh|discriminate L].
apply Bool.andb_true_iff in Test as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys Shape Tail];subst x y xs ys.
destruct v as[[key]|fs|ty fs];try discriminate Shape.
exists key;exact(conj eq_refl (Provide key eq_refl)).
Qed.
End Qz3487.

Module Qz3488.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd Qzb Qz1c9e Qz342 Qz30f Qz1d0 Qz347a Qz1db Qzf Qz1029.
Import Qz3487 Qz953 Qz1038 Qza1.
Import Qz2586 Qz223c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.
Import extra.

Local Definition sender_site:=ether_call[sender_operand;credit_amount "gra"].

Local Definition second_sender(p:prog 64):bool:=
match p with
|Seq _ (Seq (Call _ f (Var Local k::_)) _)=>bool_decide(f=strlit "create_ether") &&bool_decide(k=strlit "sender")
|_=>false end.

Local Example sender_order:collect_sites second_sender message_continuation=[].
Proof. vm_compute;reflexivity. Qed.

Lemma sender_first {F}(s v:state 64 F)args next rest:
lreach message_continuation s(Seq (ether_call args)(Seq (ether_call next)rest))v ->
sender_site<>ether_call next.
Proof.
intros Site Eq;unfold sender_site,ether_call in Eq;injection Eq as <-.
pose proof(Qz1c9e.selected_lexical_site _ _ _ _ _ Site
(eq_refl:second_sender(Seq(ether_call args)(Seq sender_site rest))=true))as InSite.
rewrite sender_order in InSite;contradiction.
Qed.




Definition credit_address {F}(s:state 64 F)(key:word 64):=
forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
w2n key+27<=w2n bs+80 \/exists msg fence first,reserved_address_key s bs tx msg fence first key.
End Qz3488.

Module Qz3489.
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
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import Qz988 Qz2c1 Qz2208 Qzff3 Qz12c Qz257 Qz50f Qz45f Qz19c3 Qz220f Qz26 Qz30c Qz2229 Qz1e Qz7ca Qz1dd Qz1d0 Qzc94 Qz3486 Qz10f8 Qz3487 Qz3488 Qz1e3 Qzf Qz15 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2de9 Qz222d Qz2ef.
Definition fee_history {F}(start:state 64 F) lower:=
kloop_word start lower /\ returning_environment_word start lower.

Definition fee_word_from_entry {F}(en u:state 64 F):=
forall env,FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->
gas_cell u env 32=gas_cell en env 32.
End Qz3489.

Module Qz348a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz351 Qz509 Qz1e Qz2d83 Qz348 Qz1dd Qz1d0 Qz2dc8 Qz3489 Qz110d Qz1db Qz1e3 Qzf Qz15 Qz19c0 Qz1e2 Qz1755.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.

Local Example settled_scope:route_root_checks [binding_tail](decl_name "used_before_refund")tx_body=true.
Proof. vm_compute;reflexivity. Qed.

Definition fee_at_message {F}(start en site:state 64 F) bo arr pl rows n bs ws:=
transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)site /\
ordinary_environment_at_message start site bo arr pl rows n bs ws /\
block_environment_rows site bs bo /\fee_word_from_entry en site.

Lemma fee_origin {F}(start en s:state 64 F)lower:
mapped start ->reached Qz15.entry_call start tx_body en ->
reached tx_body en message_continuation s ->lower<=clock s ->
exists site ls ret val,
reached tx_body en invoke_message site /\lower+1<=clock site /\
Qz1d0.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One /\
evaluate(message_wrapper,set_locals ls(dec_clock site))=(Some(panSem.Return val),ret) /\
lower<=clock ret /\s=set_var(strlit "out")val(set_locals(locals site)ret).
Proof.
intros M R Site Time.
destruct(recover_relative_route _ _ _ _ _ _ _ _ settled_output_route settled_scope (proj1 M) R Site)
as(c & At & q & u & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ R At))as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ c u settled_output_route C Edge)
as(pc & ls & rt & val & z & Entry & Returned & ->).
pose proof Entry as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate Look].
pose proof(evaluate_clock _ _ _ _ Returned)as T;change(clock z<=clock c-1)in T;change(lower<=clock z)in Time.
exists c,ls,z,val;split;[exact At|split;[lia|exact(conj Entry(conj Returned(conj Time eq_refl)))]].
Qed.
End Qz348a.

Module Qz348b.
Import Qz3117.
Import Qz2e73.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import ffi.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import ListNotations.

Import Qzc93 Qz12c Qzb Qz3455 Qz45e Qz96 Qz26 Qz3c6 Qz1e Qz2ef Qz7ca Qz1d0 Qz3478 Qz3485 Qz347e Qz347d Qz1104 Qz1b64 Qz1db Qz1e3 Qzf Qz15 Qz1a0 Qz2e65 Qz1e2 Qz1847 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.







Import Qz3489 Qz348a.
End Qz348b.

Module Qz348c.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qzcf9 Qzcf0 Qzff3 Qz12c Qzd Qz257 Qz3455 Qz150d Qzcfb Qzd71 Qz96 Qz26 Qz30c Qz2a32 Qz19c2 Qz1e Qz2df1 Qz2ef Qz7ca Qz1dd Qz1d0 Qza0 Qz10f8 Qz1e3 Qzf Qz15 Qz2a0d Qz2a15 Qz7b0 Qz2d86 Qz2df4.
Import Qz1f70 Qzcfa.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Definition receipt_system_writers(start:state 64 HostMemory.HostMemory)lower bo:=
forall call u ls fin rv args,let sys:=set_locals ls(dec_clock u) in
((call=beacon_call /\reached Qz15.entry_call start beacon_call_site u) \/
(call=history_call /\ exists b z,reached Qz15.entry_call start beacon_call_site b /\
evaluate(beacon_call,b)=(None,z) /\reached first_system_site b history_call_site u /\
state_frame u=state_frame z /\clock u<=clock z)) ->
call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args ->
system_call_entry args u sys ->
reached Qz15.entry_call start call u ->reached call u body sys ->
state_frame sys=state_frame u ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
pm_callbacks start sys lower(bo+n2w 32)%w /\
forall v w,reached body sys system_incorporate_then_mark v ->
evaluate(system_incorporate_call,v)=(None,w) ->gas_cell w bo 32=gas_cell v bo 32.
End Qz348c.

Module Qz348d.
Import Qz3117.
Import Qz2e73.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import words.
Import asm.
Import alignment.
Import Qz2ef Qz2d70 Qz1e3 Qz96 Qz4b6 Qz1833 Qz1832 Qzff8 Qz2221 Qzff3 Qz257 Qz12c Qz250.
Import Qzcf0 Qz208 Qz17f3 Qzb Qz150d Qz45f Qz5f6 Qz1864 Qz186a Qz45e Qz2d85 Qz2d3c Qz2d3b Qz26 Qz30c Qzd6c Qz2791 Qz19a3 Qz2d7a Qz1d1 Qz1e Qz2d25 Qz19ba Qz7ca Qz157b Qz9ab Qz1d0 Qz1862 Qz1db Qzf Qz15 Qza01 Qz1a0 Qz1e2 Qz1755 Qz1ae9 Qz18b1 Qz2d21 Qz2d20 Qz2005 Qz9b.
Import Qz2e70 Qz1865 Qz184e.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz348a Qz2de7 Qz19c0.
Import Qz3119.
Theorem receipt_invocation_catalog input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached Qz15.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached Qz15.entry_call start tx_body pre ->inv pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall en sc,reached Qz15.entry_call start tx_body en ->reached tx_body en invoke_message sc ->lower<=clock sc ->
admitted_invocation start en sc lower bs arr /\
(88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->
block_environment_rows en bs bo ->fee_at_message start en sc bo arr pl rows n bs ws) /\
inv sc /\warmed_catalog_range start sc bo arr pl rows n bs ws bo /\
(FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
w2n(block_key_address bs)+52<=w2n bo ->gas_cell sc bo 32=gas_cell en bo 32).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
assert(EnvS:forall pre mid e,reached Qz15.entry_call start tx_body pre ->inv pre ->evaluate(Qz9ab.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower).
{ intros pre mid e Rpre _ Fresh Path Time.
exact(guarded_environment_seeds input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
}
intros en sc Ren Visit TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct receipt_index_checks as(Ex & Check & _).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _ (proj1(path_mapped _ _ _ _ M Ren)) Visit eq_refl)as Way.
rewrite tx_body_split in Way.
destruct(caller_path_seq_inv _ _ _ _ _ _ Way route_mark_tx_body)as(mid & Fresh & Route).
pose proof(caller_path_retag transaction_route_mark process_message_binding _ _ _ _ Route binding_invoke retag_prop)as Path.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(_ & InvSite & _ & e & PathE & TimeE & FrameE & _ & Older & RowFrame & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
split.
{ destruct(initialized_beacon_spans input ctxt s0 k b lower D U P TimeB Beacon)as(other & hdr & block & count & _ & _ & Sp & Pl & _).
unfold has_word in Name,Pl;rewrite Name in Pl;injection Pl as <-.
assert(Fsite:reached Qz15.entry_call start Qz9ab.fresh_tx_call en)
by(eapply reached_child;[exact Ren|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start en mid lower bs pl rows n bo arr ws M B U P
ltac:(lia) Fsite Fresh (proj2 Ien ws eq_refl) Rows)as(Keep & Gap).
refine(admission_cache_at_invocation input ctxt s0 k en mid e sc first lower bs pl rows n bo arr ws (fun c=>c=ws)
D U P _ Path _ RowFrame).
{
assert(LowCell:forall c,c=ws ->w2n c+8<=w2n bs)by(intros c ->;exact Low).
exact(conj Ren(conj Fresh(conj PathE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed(conj Sp
(conj (ex_intro _ ws eq_refl)(conj LowCell(conj Ien(conj (eq_trans Keep Word) Gap))))))))))))). }
exists en,mid;refine(conj Ren(conj Fresh(conj PathE(conj Path(conj TimeE(conj _ (conj FrameE Older))))))).
exact(admission_heap_at_environment input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Ren Fresh PathE TimeE Mf Catalog Receipt Seed Sp Low Ien (eq_trans Keep Word) Gap). }
split.
{ intros Bs88 KeyLo KeyBound Gap.
destruct(guarded_beneficiary_environment_reach input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Init (fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))
Ren Fresh PathE TimeE Mf Seed Low Sponge Bs88 KeyLo KeyBound BoArr Gap)
as(GapE & Interval & env & hp & KeepE & Floor & Fit & Hp & _ & Loc).
split;[exact InvSite|split;[split|split]].
- exact(Cat (block_key_address bs) ltac:(lia) ltac:(lia)
(conj(lowered_interval_protected e bs pl rows n bo arr Interval)(conj RS IR))Cnt ws eq_refl).
- exact(proj2(proj2(Loc _ _ Visit))).
- exact(RowFrame _ GapE).
- intros other Named;rewrite(proj1(Loc _ _ (reached_root _ _)))in Named;injection Named as <-.
exact(eq_trans(Older _ _ Hp Floor Fit)KeepE). }
split;[exact InvSite|].
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|].
intros Bo Key.
destruct(guarded_environment_layout_reach input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Init (fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))
Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(_ & _ & Kept & _).
assert(Re:reached tx_body en environment_allocation e).
{ rewrite tx_body_split;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ PathE)].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(block_record_above_sponge _ _ start e lower environment_after_block M B U P
(reached_trans _ _ _ _ _ _ Ren Re) TimeE)as(out & hp & NameE & Hp & Front & Floor).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Men)
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) Re)),Bo in NameE;injection NameE as <-.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & _ & Rcs & End & _).
assert(Offset:w2n(bo+n2w 32)%w=w2n bo+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
unfold gas_cell;rewrite(Older hp (bo+n2w 32)%w Hp ltac:(lia) ltac:(lia));apply Kept;lia.
Qed.
End Qz348d.

Module Qz348e.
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
Import Qz150d Qz150b Qz1751 Qzd5b Qz1752 Qzd37 Qzd35 Qz208 Qz1e2 Qz953 Qz12c Qz1a0 Qz96 Qzb Qz2ef Qz1e Qz15 Qzf Qzd Qz1dd Qz1d0 Qz1e3 Qz30c Qz7ca Qza14 Qza16 Qzd71 Qzd39 Qz432 Qz1306 Qz1509 Qz14d4 Qz1505 Qza0 Qzd17 Qz822 Qzc7 Qz9c9 Qz459 Qzcfb Qzcfa Qzcf9 Qz9ab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz1865 Qz150b Qz1866 Qz1839 Qz84d Qzc42 Qz145a Qza12 Qzd7b Qzd75 Qz1448 Qz1459 Qz819 Qz3c6.

Import Qzf0f Qz131a Qz116e Qze6d Qza0c Qzdff Qze6a Qz848 Qzf12 Qzd79 Qz89e Qzc45.
Import lemmas.
Lemma sparse_block_index {F}(s t:state 64 F)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->heap_ptr_at t top ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->block_words_frame s t hp bs ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros((_ & PlLo & PlEnd & _) & _ & Ix & _) H T Grow Dom Byte Keep (h1 & item & P & (D & Cell) & R & W).
destruct Ix as(h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _).
unfold heap_ptr_at in H,Ptr,P;rewrite H in Ptr,P;injection Ptr as <-;injection P as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as HB.
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Bind In)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q items)by(rewrite ListEq;apply in_elt).
destruct(proj1 Group q I)as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp q Fresh)as Ready.
assert(E:item=q).
{ apply(reusable_address_unique s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[account_index_table record_offset]in Q;congruence. }
subst item.
exists top,q;split;[exact T|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- unfold gas_cell in *;rewrite Keep;[exact Cell| | |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp top q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len x Seg [L End].
pose proof(instance_span s hp q b len Fresh Seg)as(Lower & Roof).
pose proof(Apart bs 80 b len (or_introl(conj eq_refl eq_refl)) Seg)as A.
pose proof(proj1 Fresh);unfold segment_apart in A;unfold sourceBase in *;apply Keep;lia.
Qed.
End Qz348e.

Module Qz348f.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz19ba Qz3ce Qz19bb Qz1866 Qz1812 Qz150d Qz157b Qz819 Qza12 Qz12c Qz1a0 Qz1d0 Qz1dd Qz15 Qz1e Qz2ef Qz1e3 Qz7ca Qz1e2 Qzc8f Qz208 Qza0 Qz9b Qz1754 Qz1755 Qz1757.
Open Scope N_scope.

Import Qz19bd Qz10f8 Qz19be Qzd83 Qzd14 Qz9ab Qz1753 Qzd35 Qz17fa Qz50a Qz351 Qz114a Qz9c9 Qz1757 Qz15 Qz24e Qz30c Qzc7 Qz822 Qza16.


Import Qzcf0 Qzcf9 Qz19bf Qz19c0 Qz348e Qz116e Qz9ca.
Import finite_map.

Import Qzcfb Qzc94 Qza2 Qz188e Qz2df0 Qz24e Qza1 Qzcf0 Qzcfa Qz2d87 Qz17f3 Qz1d1.
Import string.
Import mlstring.
Local Lemma open_declaration {F} mark target (u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u (Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

(* history_tail_effects with a state_frame-invariant predicate (as loop_prefix_frames). *)

Theorem catalog_prefix_actual (start b initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws (Q:state 64 HostMemory.HostMemory->Prop):
let J:=fun s=>mapped s /\prior_withdrawal_catalog s bo arr pl rows n bs ws /\Q s in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
(forall u v,state_frame v=state_frame u ->Q u ->Q v) ->
(forall u v,reached Qz15.entry_call start Qz9ab.fresh_tx_call u ->
lower<=clock u ->evaluate(Qz9ab.fresh_tx_call,u)=(None,v) ->
prior_withdrawal_catalog u bo arr pl rows n bs ws ->Q u ->Q v) ->
(forall u v,mapped u ->evaluate(history_ancestor_call,u)=(None,v) ->
prior_withdrawal_catalog u bo arr pl rows n bs ws ->Q u ->Q v) ->
reached Qz15.entry_call start beacon_call_site b ->J b ->
(forall bret,evaluate(beacon_call,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached first_system_site b history_call_site h ->
(exists z,evaluate(beacon_call,b)=(None,z) /\clock h<=clock z /\state_frame h=state_frame z) ->
evaluate(history_call,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)initial ->lower<=clock initial ->J initial.
Proof.
intros J M B U P Frame Fresh Anc R Jb BeaconJ HistJ Site Time.
assert(Same:forall u v,state_frame v=state_frame u ->J u ->J v).
{ intros u v E (Mu & C & G);split;[change(mapped(state_frame v));now rewrite E|split].
- exact(prior_withdrawal_catalog_frame u v bo arr pl rows n bs ws Mu E C).
- exact(Frame u v E G). }
destruct(systems_before_loop start initial M Site)as(b0 & At & Path).
assert(E0:b0=b)by(exact(unique_beacon_call_state start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq beacon_call after_beacon)b)in Way.
destruct(after_seq_path block_tx_spine _ initial b beacon_call after_beacon eq_refl Way)as(bret & Beacon & NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration block_tx_spine _ initial bret(strlit "lasth")One history_hash_init(Seq choose_history_hash history_call_site)eq_refl NextB)as(val & Arg & Valid & More).
destruct(after_seq_path block_tx_spine _ initial _ choose_history_hash history_call_site eq_refl More)as(h & Hash & History).
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq history_call after_history)h)in History.
destruct(after_seq_path block_tx_spine _ initial h history_call after_history eq_refl History)as(hret & Run & Tail).
assert(Rb:reached first_system_site b after_beacon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached first_system_site b history_call_site h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached first_system_site b after_history hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:state_frame h=state_frame(set_var(strlit "lasth")val bret)).
{ exact(read_only_observation(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(BeaconJ bret Beacon ltac:(lia) Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh (ex_intro _ bret (conj Beacon(conj (ltac:(lia):clock h<=clock bret) SF))) Run ltac:(lia) Jh)as Jhret.
refine(proj2(history_tail_effects_sf _ b initial _ _ _ J Same _ Tail history_tail_checked(path_code _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(classify_loop_effect p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as(Mu & C & G);split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split].
+ exact(fresh_call_prior_withdrawal_catalog start u v lower bo arr pl rows n bs ws M B U P ltac:(lia) Visit Run1 C).
+ exact(Fresh u v Visit ltac:(lia) Run1 C G).
- destruct Old as(Mu & C & G);split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split].
+ exact(history_ancestor_preserves_catalog u v bo arr pl rows n bs ws Mu Run1 C).
+ exact(Anc u v Mu Run1 C G).
Qed.
End Qz348f.

Module Qz3490.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz1cd5 Qz20f7 Qz208 Qz12c Qz257 Qz150d Qz1866 Qz1754 Qz3ce Qz248 Qz45e Qz1e Qz19ba Qz7ca Qz1dd Qz1d0 Qza0 Qz30f0 Qz1812 Qzf Qza12 Qz15 Qz9c3 Qz1a0 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem decoder_entry_cache (start s t:state 64 HostMemory.HostMemory) lower bs pl rows n bo arr c rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
reached Qz15.entry_call start tx_decoder_body s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs c ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros M B U P Cut At Run C (hp & world & item & Ptr & Work & Cache & Place & Gap).
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
destruct(decoder_catalog_older start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) At H ltac:(lia) Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Work as(Low & _).
pose proof(cache_regions_fit s h world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t h top world item Cache Grow _ Dom Byte _).
+ exact(run_keeps_key (strlit "ws")outside_state_init (proj1 decoder_keeps_ws)(tx_decoder_body,s)(path_code _ _ (proj1 M) _ _ At)ltac:(vm_compute;reflexivity)_ _ Run).
+ intros b len a Reg [L R];specialize(Fit b len Reg);apply Older;lia.
- destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Older;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(proj2(older_block_rows s t bs pl rows n bo arr c h _ C H Dom Byte Older Sep)).
Qed.

Definition guarded_cache (start first:state 64 HostMemory.HostMemory) bo arr pl rows n bs ws s :=
guarded_transaction_state first bo arr pl rows n bs ws s /\entry_cache start s bs arr.

Lemma guarded_cache_entry (start first:state 64 HostMemory.HostMemory) lower bo arr pl rows n bs ws en:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->
guarded_cache start first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_cache start first bo arr pl rows n bs ws u ->
guarded_cache start first bo arr pl rows n bs ws v) ->
reached Qz15.entry_call start tx_body en ->lower<=clock en ->guarded_cache start first bo arr pl rows n bs ws en.
Proof.
intros M B U P Seed Body At Cut.
set(I:=guarded_cache start first bo arr pl rows n bs ws).
assert(Frame:forall u v,state_frame v=state_frame u ->I u ->I v).
{ intros u v E (G & Cache);split.
- exact(guarded_transaction_frame first bo arr pl rows n bs ws u v E G).
- change(entry_cache start (state_frame v) bs arr);rewrite E;exact Cache. }
refine(reached_transaction_entry_invariant start lower I Frame _ Body en M At Cut Seed).
intros u v rv Site Run T ((Mu & [Out Cat] & Word & Rows) & Cache).
split;[|exact(decoder_entry_cache start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Cache)].
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(decoder_receipt_rows start u v lower bs pl rows n bo arr ws rv M B U P T Site Run (Cat ws eq_refl) Rows)as(E & End).
split;[exact(mapped_preserved _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(decoder_preserves_output start u v lower rv bo arr (n2w 0) M B U P ltac:(lia) Site Run Out).
- intros c C;exact(decoder_prior_withdrawal_catalog start u v lower rv bo arr pl rows n bs c M B U P T Site Run (Cat c C)).
Qed.
End Qz3490.

Module Qz3491.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzcf0 Qz208 Qz17f3 Qzd Qz150d Qz45f Qz19bf Qz26 Qz30c Qz1e Qz19ba Qz7ca Qz1d0 Qz3144 Qz3490 Qz30f0 Qzf Qz15 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition cache_changes (start b:state 64 HostMemory.HostMemory) lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
(forall init,reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)init ->lower<=clock init ->
guard init ->entry_cache start b bs arr ->entry_cache start init bs arr) /\
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->entry_cache start u bs arr ->entry_cache start v bs arr).
End Qz3491.

Module Qz3492.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz348f Qzcf9 Qzcf0 Qzcfb Qzcfa Qz1e Qz19ba Qz7ca Qz1d0 Qza0 Qz10f8 Qz3491 Qz30f0 Qz30f1 Qz15 Qz1e2.
Open Scope N_scope.

Import finite_map.

Import string.
Import mlstring.
Local Opaque evaluate guestAst.

Definition cache_system_returns (b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
(forall z,evaluate(beacon_call,b)=(None,z) ->lower<=clock z ->guard z) /\
(forall h v,reached first_system_site b history_call_site h ->
(exists z,evaluate(beacon_call,b)=(None,z) /\clock h<=clock z /\state_frame h=state_frame z) ->
evaluate(history_call,h)=(None,v) ->lower<=clock v ->guard h /\guard v).

Definition cache_calls (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
let Q:=fun s=>entry_cache start s bs arr in
(forall z,evaluate(beacon_call,b)=(None,z) ->lower<=clock z ->guard b ->guard z ->Q b ->Q z) /\
(forall h v,reached first_system_site b history_call_site h ->
(exists z,evaluate(beacon_call,b)=(None,z) /\clock h<=clock z /\state_frame h=state_frame z) ->
evaluate(history_call,h)=(None,v) ->lower<=clock v ->guard h ->guard v ->Q h ->Q v) /\
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->Q u ->Q v).

Theorem cache_changes_from_calls (start b:state 64 HostMemory.HostMemory) lower bo arr pl rows n bs ws:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start beacon_call_site b ->
w2n bs<=w2n arr ->guarded_transaction_state b bo arr pl rows n bs ws b ->
cache_system_returns b lower bo arr pl rows n bs ws ->
cache_calls start b lower bo arr pl rows n bs ws ->cache_changes start b lower bo arr pl rows n bs ws.
Proof.
intros M B U P R Before Gb (Beacon & Hist) (BeaconStep & HistoryStep & Tx).
split;[|exact Tx].
intros initial Site Time _ First.
refine(proj2(proj2(catalog_prefix_actual start b initial lower bo arr pl rows n bs ws
(fun s=>entry_cache start s bs arr) M B U P _ _ _ R
(conj(proj1 Gb)(conj(proj2(proj1(proj2 Gb))ws eq_refl)First)) _ _ Site Time))).
- intros u v E C;change(entry_cache start(state_frame v)bs arr);rewrite E;exact C.
- intros u v Visit T Run C;exact(fresh_entry_cache start u v lower bo arr pl rows n bs ws M B U P T Visit Run C Before).
- intros u v Mu Run C;exact(ancestor_entry_cache start u v bo arr pl rows n bs ws Mu Run C Before).
- intros z Run T (_ & _ & Cache);pose proof(Beacon z Run T)as G.
exact(conj(proj1 G)(conj(proj2(proj1(proj2 G))ws eq_refl)(BeaconStep z Run T Gb G Cache))).
- intros h v Rh Prior Run T (_ & _ & Cache).
destruct(Hist h v Rh Prior Run T)as(Gh & Gv).
exact(conj(proj1 Gv)(conj(proj2(proj1(proj2 Gv))ws eq_refl)(HistoryStep h v Rh Prior Run T Gh Gv Cache))).
Qed.
End Qz3492.

Module Qz3493.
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
Import Qz1cd5 Qz20f7 Qz84d Qz84b Qz12c Qzd Qz257 Qzb Qz1866 Qz248 Qz45e Qz96 Qz1ee Qz270b Qz2ac3 Qz11 Qz1210 Qz1e Qzc45 Qz7ca Qz1dd Qz1d0 Qza14 Qza0 Qz30f0 Qz1569 Qz1e3 Qzdff Qzf20 Qz819 Qz156a Qza12 Qz15 Qz9c3 Qz29ff Qz7af Qz7b0 Qz1a0 Qza0c Qzd7b Qz145a Qzc46.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz3350 Qz2b8e Qzc42 Qz2ef Qz14fd Qz13fc.
Local Opaque evaluate guestAst.


Import Qz26c2 Qz1a37 Qz2b8a Qza0c Qz819 Qza12 Qz13fc.

Import Qz2b8b.
Theorem mark_account_origin (start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
builder_index_origin s t.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold heap_ptr_at in PH;rewrite H in PH;injection PH as <-.
refine(account_index_origin_step s t hp top index H Top (proj1 Span) Ix Name Dom Byte
(Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) _).
intros b len a P0 Cell.
pose proof(proj2(instance_span s hp index b len Ix P0))as End.
specialize(IndexGap b len P0);unfold contained_word in Cell;unfold segment_apart in IndexGap.
apply Write;[lia|];intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3493.

Module Qz3494.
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
Import Qz1cd5 Qz20f7 Qz84d Qz84b Qz12c Qzd Qz257 Qzb Qz1866 Qz248 Qz45e Qz96 Qz1ee Qz270b Qz2ac3 Qz11 Qz1210 Qz1e Qzc45 Qz7ca Qz1dd Qz1d0 Qza14 Qza0 Qz30f0 Qz1569 Qz1e3 Qzdff Qzf20 Qz819 Qz156a Qza12 Qz15 Qz9c3 Qz29ff Qz7af Qz7b0 Qz1a0 Qza0c Qzd7b Qz145a Qzc46.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz3350 Qz2b8e Qzc42 Qz2ef Qz14fd Qz13fc.
Local Opaque evaluate guestAst.

Theorem prior_mark_reads (start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
forall bound,history_reads_within s dir (heap_reads bound) ->
history_reads_within t dir (heap_reads bound).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own bound Reads.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold heap_ptr_at in PH;rewrite H in PH;injection PH as <-.
refine(prior_reads_step s t dir bound hp top parts records zones index Reads Dir Name Ix
(path_mapped _ _ _ _ M Site) Top (proj1 Span) Dom Byte
(Names _ (or_intror(or_intror(or_introl eq_refl)))) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) _).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp /\segment_apart b len packet (w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(directory_piece_bounds _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(instance_span s hp index b len Ix P0))(IndexGap b len P0)). }
unfold contained_word in Cell;unfold segment_apart in Space;apply Write;[lia|].
intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3494.

Module Qz3495.
Import Qz3493.
Import Qz2bac.
Import Qz3494.
Import Qz33a5.
Import Qz2bae.
Import Qz2bab Qz2ba7.
Import Qz2bb2 Qz3305 Qz21cc Qzf0f Qz145a.
Import Qz2ba5.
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
Import Qz1cd5 Qz20f7 Qz84d Qz84b Qz12c Qzd Qz257 Qzb Qz1866 Qz248 Qz45e Qz96 Qz1ee Qz270b Qz2ac3 Qz11 Qz1210 Qz1e Qzc45 Qz7ca Qz1dd Qz1d0 Qza14 Qza0 Qz30f0 Qz1569 Qz1e3 Qzdff Qzf20 Qz819 Qz156a Qza12 Qz15 Qz9c3 Qz29ff Qz7af Qz7b0 Qz1a0 Qza0c Qzd7b Qz145a Qzc46.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz3174 Qz3304 Qz3303 Qzc42 Qz2ef Qz14fd Qz13fc.
Local Opaque evaluate guestAst.

Theorem mark_read_layout (start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
entry_cache start s bs arr ->
(forall hp world item,heap_ptr_at s hp ->witness_storage_cache s hp world item ->
forall b len,instance_segments item b len ->~contained_word b len (packet+n2w 40)%w) ->
builder_cache_layout s dir ->storage_cache_header s bs ->packet_cache_registry s bs arr packet ->history_handoff t bs arr /\builder_cache_layout t dir /\
((forall tab,FLOOKUP(globals t)(builder_index_name true)=Some(ValWord tab) ->
w2n tab+88<=w2n packet) ->storage_cache_header t bs /\forall key,pending_archive s bs arr packet key ->current_archive t bs arr key) /\
(forall key,(forall w q,live_cache s w q ->cache_buffer_order bs key q) ->
forall h w q,heap_ptr_at t h ->witness_storage_cache t h w q ->cache_buffer_order bs key q).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own (h & world & item & Ptr & Work & Cache & Place & Gap) Apart Seed Header Registry.
pose proof(mark_account_origin start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns
Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own)as MarkIx.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite frame_slot_offset in Small by(pose proof(w2n_lt hp);lia);lia]. }

assert(Initial:sourceBase<=w2n world).
{ refine(N.le_trans _ _ _ _ Low);vm_compute;discriminate. }
assert(After:witness_storage_cache t top world item).
{ refine(cache_regions_frame s t hp top world item Cache (proj1 Span) _ Dom Byte _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(system_mark_dec,s)
(path_code _ _ (proj1 M) _ _ Site)mark_world_keep _ t Done).
- intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold contained_word in Cell;lia|].
apply Write;[unfold contained_word in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)]. }
pose proof Catalog as FullCatalog.
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold heap_ptr_at in PH;rewrite H in PH;injection PH as <-.
assert(LiveS:live_cache s world item).
{ exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))). }
split.
{ refine(mark_history_handoff start s t lower packet hp rv bs arr world item M Base U P Site Out H Valid Done Cut ltac:(lia) LiveS _ _ Registry).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros other bound Reads.
pose proof Reads as(_ & _ & _ & _ & (_ & Tab & _) & _).
rewrite(proj1(proj2 Dir))in Tab;injection Tab as <-.
exact(prior_mark_reads start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns
Sponge M Base U P Site Out Done Cut Tables FullCatalog Msg Ext Own bound Reads). }
split;[|split].
3:{ intros key Safe h w q _ (World & (_ & SlotQ) & _ & _ & Rq).
destruct After as(Wt & (_ & St) & _ & _ & R).
rewrite Wt in World;injection World as <-.
assert(q=item).
{ refine(reusable_address_unique t h top q item (fresh_instance_is_reusable _ _ _ Rq)
(fresh_instance_is_reusable _ _ _ R) _);rewrite St in SlotQ;now injection SlotQ. }
subst q;exact(Safe world item LiveS). }
2:{ intros EarlyIndex.
assert(New:live_cache t world item).
{ exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
split.
2:{ intros key Pending w q Q.
destruct(live_cache_unique t world item w q New Q)as(-> & ->).
refine(Pending t hp H (mark_storage_identity start s t lower packet hp rv M Base U P Site Out H Valid Done Cut ltac:(lia) EarlyIndex)
MarkIx (Names _ (or_intror(or_intror(or_introl eq_refl)))) _ Dom Byte Write world item LiveS).
intros p Hp;unfold heap_ptr_at in Hp,Top;rewrite Top in Hp;injection Hp as <-;exact(proj1 Span). }
refine(mark_storage_header start s t lower packet hp rv bs world item M Base U P Site Out H Valid Done Cut ltac:(lia) Header LiveS _ EarlyIndex).
exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
refine(builder_cache_layout_step s t dir hp top parts records zones index world item Seed _ _ Dir Name Ix
(path_mapped _ _ _ _ M Site) Top (proj1 Span) Dom Byte
(Names _ (or_intror(or_intror(or_introl eq_refl)))) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) _).
- exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp /\segment_apart b len packet (w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(directory_piece_bounds _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(instance_span s hp index b len Ix P0))(IndexGap b len P0)). }
unfold contained_word in Cell;unfold segment_apart in Space;apply Write;[lia|].
intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz3495.

Module Qz3496.
Import Qz2bac.
Import Qz33a5.
Import Qz2bae.
Import Qz2ba7 Qz1583.
Import Qz2bb2 Qz13fa Qz1cd5 Qzc46.
Import Qz2ba5.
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
Import Qz1cd5 Qz20f7 Qz84d Qz84b Qz12c Qzd Qz257 Qzb Qz1866 Qz248 Qz45e Qz96 Qz1ee Qz270b Qz2ac3 Qz11 Qz1210 Qz1e Qzc45 Qz7ca Qz1dd Qz1d0 Qza14 Qza0 Qz30f0 Qz1569 Qz1e3 Qzdff Qzf20 Qz819 Qz156a Qza12 Qz15 Qz9c3 Qz29ff Qz7af Qz7b0 Qz1a0 Qza0c Qzd7b Qz145a Qzc46.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Qz3174 Qz3495 Qz3303 Qz3300 Qz14f9 Qz14d4 Qz13fc Qz14fd.
Local Opaque evaluate guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition marked_layout (start sys:S) bs arr :=
exists before mark packet dir,reached body sys system_incorporate_then_mark before /\
has_word before(strlit "out")packet /\evaluate(system_incorporate_call,before)=(None,mark) /\
entry_cache start mark bs arr /\builder_cache_layout mark dir /\storage_cache_header mark bs /\packet_cache_registry mark bs arr packet /\
(forall buf,FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
pending_archive mark bs arr packet buf /\forall w q,live_cache mark w q ->cache_buffer_order bs buf q) /\
forall hp world item,heap_ptr_at mark hp ->witness_storage_cache mark hp world item ->
forall b len,instance_segments item b len ->~contained_word b len (packet+n2w 40)%w.

Theorem joined_read_layout (start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->joined_incorporation sys fin rv bs pl rows n bo arr cell ->
marked_layout start sys bs arr ->entry_cache start fin bs arr /\history_handoff fin bs arr /\exists dir,builder_cache_layout fin dir /\
((forall buf tab,FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
FLOOKUP(globals fin)(builder_index_name true)=Some(ValWord tab) ->w2n tab+88<=w2n buf) ->
archived_header sys fin bs arr) /\
(forall buf,FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
forall hp w q,heap_ptr_at fin hp ->witness_storage_cache fin hp w q ->cache_buffer_order bs buf q).
Proof.
intros M Base U P Root Run Cut Sponge Merge (u & v & out & dir & Ru & Out & Ev & Cache & Layout & Header & Registry & Order & Apart).
destruct Merge as(before & mark & last & packet & tx & log & buf & directory & floor & msg & fence & tab & stop &
At & Packet & Inc & Mark & RetFrame & Geo & J & Early & Room & Ext & Rows & Output & Keep & Gr & Safe).
assert(u=before)by exact(incorporate_site_unique sys u before(path_code _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as <-.
unfold has_word in Out;rewrite Packet in Out;injection Out as <-.
assert(Visit:reached body sys system_mark_dec mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:has_word mark(strlit "out")packet)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Inc);exact Packet).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
assert(Ident:dir=directory).
{ destruct Layout as((_ & _ & _ & _ & _ & (_ & A & _) & _) & _).
destruct Safe as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & B & _) & _).
rewrite A in B;now injection B. }
subst dir.
split.
- change(entry_cache start(state_frame fin)bs arr);rewrite RetFrame.
exact(mark_entry_cache start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P (reached_trans _ _ _ _ _ _ Root Visit) OutM Mark ltac:(lia) Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl)) Cache Apart).
- destruct(mark_read_layout start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P (reached_trans _ _ _ _ _ _ Root Visit) OutM Mark ltac:(lia) Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl)) Cache Apart Layout Header Registry)as(Saved & End & Storage & Key).
split;[exact(history_handoff_same last fin bs arr RetFrame Saved)|].
exists directory.
split;[exact(builder_layout_same last fin directory RetFrame End)|split].
{ intros Bound;apply(archived_header_frame last fin sys sys bs arr RetFrame eq_refl).
assert(Low:forall ix,FLOOKUP(globals last)(builder_index_name true)=Some(ValWord ix) ->
w2n ix+88<=w2n packet).
{
intros ix Name;destruct Geo as[BufKey _ _ _ _ BufEnd _].
specialize(Bound buf ix BufKey).
rewrite(f_equal (@globals 64 HostMemory.HostMemory)RetFrame:globals fin=globals last)in Bound.
specialize(Bound Name).
destruct Gr as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fence & _);lia. }
destruct(Storage Low)as(Stored & Archive);split;[exact Stored|].
intros key Name;exact(Archive key(proj1(Order key Name))). }
intros key Name hp w q.
change(heap_ptr_at(state_frame fin)hp ->witness_storage_cache(state_frame fin)hp w q ->cache_buffer_order bs key q).
rewrite RetFrame;exact(Key key (proj2(Order key Name)) hp w q).
Qed.
End Qz3496.

Module Qz3497.
Import Qz2bac.
Import Qz33a5.
Import Qz2bae.
Import Qz2ba7.
Import Qz2bb2 Qz13fa Qzc46 Qz1a0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qzcf9 Qzcf0 Qzd Qzcfb Qz45e Qzcfa Qz2ac3 Qz1e Qz19ba Qz7ca Qz1dd Qz1d0 Qza0 Qz10f8 Qz30f0 Qz3174 Qz3492 Qz1e3 Qzf Qz15 Qz1f70 Qz2df4 Qz2df8 Qz19c0 Qz1e2.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Definition history_cache_origin (b u:state 64 HostMemory.HostMemory) args :=
(reached first_system_site b history_call_site u /\
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args /\
exists z,evaluate(beacon_call,b)=(None,z) /\clock u<=clock z /\state_frame u=state_frame z).

Definition system_cache_origin (b u:state 64 HostMemory.HostMemory) args :=
(u=b /\args=beacon_args) \/history_cache_origin b u args.

Definition cache_body_steps_for (origin:state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->list (exp 64) ->Prop) (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
(forall u args ls rv fin,let sys:=set_locals ls(dec_clock u) in
origin b u args ->system_call_entry args u sys ->reached Qz15.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
guard sys ->guard fin ->joined_incorporation sys fin rv bs pl rows n bo arr ws ->
entry_cache start sys bs arr ->incorporated_cache start sys bs arr) /\
(forall u v rv,reached Qz15.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->entry_cache start u bs arr ->entry_cache start v bs arr).

Definition cache_body_steps :=cache_body_steps_for system_cache_origin.
Import Qz2ba5.
Import Qz33dd.
Definition later_cache_steps (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
cache_body_steps_for (fun b u args=>history_cache_origin b u args /\history_entry_reservations u bs arr)
start b lower bo arr pl rows n bs ws.

Import Qz2c85 Qz257 Qz264c Qz9c3 Qz7af Qz7b0.

Import Qz3496 Qz130e.
Lemma first_layout_from_mark (start sys:state 64 HostMemory.HostMemory) bs arr:
code sys=guest_table ->beacon_mark_cache start sys bs arr ->
entry_cache start sys bs arr ->marked_layout start sys bs arr.
Proof.
intros M (before & mark & packet & At & Packet & Inc & Cache)
(_ & world & item & _ & Work & (Name & _) & _).
assert(Workspace:forall ws,FLOOKUP(globals mark)(strlit "ws")=Some(ValWord ws) ->witness_cache_after_workspaces start ws).
{
assert(Visit:reached body sys system_mark_dec mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
intros ws W;rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ M system_keeps_cache_pointer Visit)),Name in W.
injection W as <-;exact Work. }
destruct(Cache Workspace)as((CacheAt & Gap) & dir & Layout & Header & Registry & Order).
exists before,mark,packet,dir;exact(conj At(conj Packet(conj Inc(conj CacheAt(conj Layout(conj Header(conj Registry(conj Order Gap)))))))).
Qed.

Lemma first_cache_from_mark (start sys:state 64 HostMemory.HostMemory) bs arr:
code sys=guest_table ->beacon_mark_cache start sys bs arr ->
entry_cache start sys bs arr ->incorporated_cache start sys bs arr.
Proof.
intros M Mark Cache.
destruct(first_layout_from_mark start sys bs arr M Mark Cache)as(before & mark & packet & dir & At & Packet & Inc & Cached & _ & _ & _ & _ & Gap).
exists before,mark,packet;exact(conj At(conj Packet(conj Inc(conj Cached Gap)))).
Qed.

(* The second system call observes the same memory and globals as the
   beacon return. Its local variables and clock may already have changed. *)
Lemma history_entry_layout (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->w2n sponge_frontier<=w2n bs ->
entry_cache start b bs arr ->
(forall ls rv z,let sys:=set_locals ls(dec_clock b)in
system_call_entry beacon_args b sys ->reached Qz15.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
beacon_mark_cache start sys bs arr /\joined_incorporation sys z rv bs pl rows n bo arr ws) ->
forall u args,history_cache_origin b u args ->lower<=clock u ->history_entry_reservations u bs arr.
Proof.
intros M B U P Site Sponge Cache First u args (_ & _ & z & Run & Time & Frame) Cut.
destruct beacon_call_shape as(Sb & Ab).
assert(At:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
destruct(open_system_call2 b z beacon_args (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Site At)) Run)
as(ls & rv & fin & Done & -> & Reach & Ent).
set(sys:=set_locals ls(dec_clock b))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Reach))as Root.
assert(T:lower<=clock fin)by exact(N.le_trans _ _ _ Cut Time).
destruct(First ls rv fin Ent Root Done T)as(Mark & Join).
destruct(joined_read_layout start sys fin rv lower bs pl rows n bo arr ws M B U P Root Done T Sponge Join
(first_layout_from_mark start sys bs arr (path_code _ _ (proj1 M) _ _ Root) Mark Cache))
as(_ & Saved & dir & Layout & Header & Order).
split;[exact(history_handoff_same fin u bs arr Frame Saved)|].
assert(Key:FLOOKUP(globals fin)builder_key=FLOOKUP(globals sys)builder_key).
{ exact(run_keeps_key _ _ (proj1 builder_key_checks)(body,sys)
(path_code _ _(proj1 M)_ _ Root) ltac:(vm_compute;reflexivity) _ _ Done). }
exists dir;split;[exact(builder_layout_same fin u dir Frame Layout)|split].
{ intros Bound;refine(archived_header_frame fin u sys u bs arr Frame _ _).
- rewrite(f_equal (@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Key.
- apply Header.
intros buf tab K I;apply(Bound buf tab);
rewrite(f_equal (@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);[now rewrite Key|exact I]. }
intros key Name hp w q.
change(heap_ptr_at(state_frame u)hp ->witness_storage_cache(state_frame u)hp w q ->cache_buffer_order bs key q).
rewrite Frame.
refine(Order key _ hp w q).
rewrite <-Key,<- (f_equal (@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Name.
Qed.

Lemma cache_steps_after_beacon (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
code start=guest_table ->
(forall ls rv z,let sys:=set_locals ls(dec_clock b)in
system_call_entry beacon_args b sys ->reached Qz15.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
beacon_mark_cache start sys bs arr) ->
(forall u args,history_cache_origin b u args ->lower<=clock u ->history_entry_reservations u bs arr) ->
later_cache_steps start b lower bo arr pl rows n bs ws ->
cache_body_steps start b lower bo arr pl rows n bs ws.
Proof.
intros M First Layout (Later & Tx);split;[|exact Tx].
intros u args ls rv fin sys Origin Entry Root Run Time G G' Joined.
destruct Origin as[(-> & ->)|History].
- exact(first_cache_from_mark start sys bs arr (path_code _ _ M _ _ Root)(First ls rv fin Entry Root Run Time)).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock fin<=clock u-1)in Ct.
exact(Later u args ls rv fin (conj History(Layout u args History ltac:(lia))) Entry Root Run Time G G' Joined).
Qed.

Theorem system_call_cache (start b u v:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x args:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->w2n sponge_frontier<=w2n bs ->
cache_body_steps start b lower bo arr pl rows n bs ws ->
system_cache_origin b u args ->
reached Qz15.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
lower<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->
guarded_transaction_state b bo arr pl rows n bs ws v ->
block_environment_rows u bs bo ->memory u x=memory b x ->
call_writers5 start lower bo arr pl rows n bs ws x b u args ->
entry_cache start u bs arr ->entry_cache start v bs arr.
Proof.
intros M Base U P Sponge (Steps & _) Origin Site Run T Gu Gv Eu W Writers Cache.
destruct(open_system_call2 u v args (path_code _ _ (proj1 M) _ _ Site) Run)as(ls & rv & fin & Done & -> & Reach & Ent).
set(sys:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
pose proof(guarded_transaction_frame b bo arr pl rows n bs ws u sys eq_refl Gu)as Gs.
pose proof(guarded_transaction_frame b bo arr pl rows n bs ws (set_locals(locals u)fin) fin eq_refl Gv)as Gf.
destruct(Writers ls rv fin Ent Root Gs Eu W Done T)as(_ & Join & _).
change(entry_cache start(state_frame u)bs arr)in Cache.
pose proof(Steps u args ls rv fin Origin Ent Root Done T Gs Gf Join Cache)as Inc.
change(entry_cache start(state_frame fin)bs arr).
exact(joined_entry_cache start sys fin rv lower bs pl rows n bo arr ws M Base U P Root Done T Sponge Join Inc).
Qed.

Theorem cache_calls_from_bodies (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x hargs:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->w2n sponge_frontier<=w2n bs ->
reached Qz15.entry_call start beacon_call_site b ->
block_environment_rows b bs bo ->
call_writers5 start lower bo arr pl rows n bs ws x b b beacon_args ->
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
(forall h,reached first_system_site b history_call_site h ->call_writers5 start lower bo arr pl rows n bs ws x b h hargs) ->
(forall z,evaluate(beacon_call,b)=(None,z) ->lower<=clock z ->block_environment_rows z bs bo /\memory z x=memory b x) ->
cache_body_steps start b lower bo arr pl rows n bs ws ->cache_calls start b lower bo arr pl rows n bs ws.
Proof.
intros M Base U P Sponge R Eb Beacon Ah Hist Return Steps.
split;[|split;[|exact(proj2 Steps)]].
- intros z Run T Gb Gz.
destruct beacon_call_shape as(Sb & Ab).
assert(At:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
exact(system_call_cache start b b z lower bo arr pl rows n bs ws x beacon_args M Base U P Sponge Steps
(or_introl(conj eq_refl eq_refl))(reached_trans _ _ _ _ _ _ R At) Run T Gb Gz Eb eq_refl Beacon).
- intros h v Rh Prior Run Tv Gh Gv.
pose proof Prior as(z & Bz & Tz & Eq).
pose proof(evaluate_clock _ _ _ _ Run).
destruct(Return z Bz ltac:(lia))as(Ez & Wz).
assert(Eh:block_environment_rows h bs bo)by(change(block_environment_rows(state_frame h)bs bo);rewrite Eq;exact Ez).
assert(Wh:memory h x=memory b x)by(change(memory(state_frame h)x=memory b x);rewrite Eq;exact Wz).
assert(At:reached history_call_site h history_call h).
{ change(reached(Seq history_call after_history)h history_call h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
rewrite Ah in At,Run.
exact(system_call_cache start b h v lower bo arr pl rows n bs ws x hargs M Base U P Sponge Steps
(or_intror(conj Rh(conj Ah Prior)))(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ R Rh) At)
Run Tv Gh Gv Eh Wh (Hist h Rh)).
Qed.
End Qz3497.

Module Qz3498.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qz30f8 Qz2dec Qz30f9 Qzff3 Qz2be Qzd6e Qz17f3 Qz1564 Qzd Qz257 Qzb Qz45f Qz5f6 Qz45e Qz2d24 Qz342 Qz26 Qz30c Qz9af Qzd6c Qz9b0 Qz1d1 Qz1e Qz9f8 Qz174d Qz2d1a Qz2d25 Qz1887 Qz1830 Qz2d04 Qz1894 Qz188a Qz1493 Qz1578 Qz7ca Qz2d2b Qz157b Qz1dd Qz9ab Qz1d0 Qz30fc Qz30fd Qz1e3 Qzf Qz819 Qz2211 Qz2226 Qz15 Qza01 Qz1e2 Qz18b3.
Import Qz2e73.
Open Scope N_scope.

Import Qz3117 Qz3119 Qz2e70 Qz2e71 Qz2e73 Qz190f.

Definition invocation_fee_links (site:state 64 HostMemory.HostMemory):=
forall bs tx log,FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fee_links tx log site.

Theorem indexed_fee_links input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
admission_links start lower ->(exists e,indexed_admission start site e lower) ->
caller_table_links site ->invocation_fee_links site.
Proof.
intros D start U P Index (e & Via & pre & mid & first & b & pl & rs & n & bo & arr & ws & cells & Path)
SiteLinks bs tx log Bs Ts J Low Before.
split;[exact SiteLinks|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(indexed_environment_owner input ctxt s0 k pre mid e first lower b pl rs n bo arr ws cells D U P Path
(Index pre mid e first b pl rs n bo arr ws cells Path))as Owner.
refine(admission_journal_ready start site e lower tx log M Via Low Before _).
destruct Via as(_pre & _mid & _ & _ & _ & _ & _ & Heap & Frame & Older).
destruct(admission_fields_from_site e site bs tx Frame Heap Older ltac:(lia) Bs Ts SiteLinks)as(Fields & Bound).
refine(conj Fields(conj Bound(Owner tx log _ _))).
- destruct Frame as(_ & _ & _ & _ & WarmKeys).
rewrite <-(WarmKeys (strlit "ts") (or_introl eq_refl));exact Ts.
- destruct Frame as(_ & _ & _ & _ & WarmKeys).
rewrite <-(WarmKeys (strlit "journal") (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact J.
Qed.
End Qz3498.

Module Qz3499.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qzb Qz3487 Qz3488 Qz15d0 Qzd8c Qzd81 Qzf Qz2586 Qz17b6 Qz1a0.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import alignment.

Theorem attach_sender_region {F}(s:state 64 F)bs tx msg fence first fence' first' left key:
message_tables_owning s bs tx msg fence first left ->
reserved_address_key s bs tx msg fence' first' key ->
message_tables_owning s bs tx msg fence first(fun b len=>left b len \/(b=key /\len=24)).
Proof.
intros(h & os & fs & ws & H & A & Max & Bs & Tx & Fence & Msg & Top & B & T & O & R & W & Active & Unique & Bounds)
(_ & right & (h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds') & Own).
pose proof(seed_runtime_group s h _ _ Active)as Group.
unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len [I|[-> ->]];[exact(Bounds b len I)|exact(Bounds' key 24 Own)]]].
split;[|exact(proj2 Active)];intros item I;split;[exact(proj1(proj1 Active item I))|].
intros b len d size [L|[-> ->]] Seg;[exact(proj2(proj1 Group item I)b len d size L Seg)|exact(proj2(proj1 Group' item I)key 24 d size Own Seg)].
Qed.
End Qz3499.

Module Qz349a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qzd80 Qzd77 Qzd6c Qz17aa Qza1 Qz1839 Qzf20 Qzf Qza01 Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition with_sender (base:word 64->N->Prop)(key b:word 64) n:=
base b n \/ (b=key /\n=24).
End Qz349a.

Module Qz349b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qzd80 Qz18b7 Qz13fc Qzd77 Qz12c Qzb Qzd7d Qz176e Qz1e Qz4b2 Qz2c4 Qz348 Qz2ef Qz1d0 Qza0 Qz2e77 Qz18c0 Qz18ba Qzd8c Qzf20 Qzdfe Qz18b3 Qz1567 Qz18bf Qz156f.
Open Scope N_scope.

Theorem payment_ordinary_wrapper {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,let more:=add_interval owns packet stop in
let Inv:=fun u=>runtime_tables_owning u bs tx msg fence first more /\
runtime_registered_packet u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) in
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\table_heap_frame s en packet stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en /\
(Inv mid ->Inv t /\(caller_table_links mid ->caller_table_links t) /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(ordinary_wrapper_result_path s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room & Layout & Span96 & Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(wrapper_prefix_registered s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(registered_message_frame mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr & Cat).
destruct(wrapper_results_keep_registered_packet post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell dir floor msg fence first more (w2n stop-w2n packet)
(fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result) as(G & C & Words).
split;[exact(registered_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
split.
{ intros Links;apply(caller_table_links_frame last t Final).
exact(payment_result_links post last packet (ValWord packet) bs tx msg fence first more (w2n stop-w2n packet)
(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Result
(caller_table_links_frame mid post Post Links)). }
intros a End;change(memory(state_frame t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qz349b.

Module Qz349c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qzd80 Qz18b7 Qz13fc Qzd77 Qz12c Qzb Qzd7d Qz176e Qz1e Qz4b2 Qz2c4 Qz348 Qz2ef Qz1d0 Qza14 Qza0 Qz2e77 Qz349b Qz18c0 Qz18d5 Qzd8c Qz1db Qz1e3 Qzf20 Qz15 Qz1a0 Qzdfe Qz18b3 Qz1567 Qz18d4.
Import Qz313f Qz2629.
Open Scope N_scope.

Section Wrapper.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition payment_process_links (entry:state 64 F) msg tx log buf dir floor fence first (regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_body en msg packet ->reached Qz15.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->registered mid ->caller_table_links en ->caller_table_links mid.

Definition payment_creation_links (entry:state 64 F) msg tx log buf dir floor fence first (regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz15.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
table_heap_frame entry route packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
gas_cell entry msg 24=Word(n2w 0) ->(forall key,List.In key storage_globals ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached message_wrapper entry route_site route ->registered route ->
registered last /\(caller_table_links route ->caller_table_links last) /\forall a,watch a ->memory last a=memory route a.

Theorem payment_wrapper_execution (site:state 64 F) ls ret msg ptr packet tx log buf dir floor fence first (owns:word 64->N->Prop)(watch:word 64->Prop):
let s:=set_locals ls(dec_clock site)in
mapped start ->reached Qz15.entry_call start invoke_message site ->
Qz1d0.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->
has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=Word ptr ->
(ptr=n2w 0 \/sourceBase<=w2n ptr) ->heap_ptr_at s packet ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(sourceBase<=w2n ptr ->registered_process_returns_at_for start lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first owns watch) ->
(sourceBase<=w2n ptr ->payment_process_links s msg tx log buf dir floor fence first owns watch) ->
payment_creation_links s msg tx log buf dir floor fence first owns watch ->
caller_table_links s ->caller_table_links ret /\
exists stop,runtime_tables_owning ret bs tx msg fence first(add_interval owns packet stop) /\
runtime_registered_packet ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\
forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process PL Create Links.
assert(Visit:reached Qz15.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached message_wrapper s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(payment_registered_route s ret msg (n2w 0) packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)
as(route & last & stop & To & End & Frame & Msg & Target & Out & Room & Span & Layout & Keys & GKeep & Init).
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop (Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)
End ltac:(lia) Msg Target Out Room Span Before Layout Keys Cell GKeep To Init)as(Last & Carry & Keep).
destruct(registered_message_frame last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr & Scan).
split.
{ apply(caller_table_links_frame last ret Frame).
apply Carry;exact(payment_prefix_links s route bs tx msg fence first packet stop owns Tables Layout Links). }
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(state_frame ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(payment_ordinary_wrapper s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns
Cover Ms Named Region Cell Low Tables Cat Run)
as(en & mid & frame & stop & To & Body & Msg & Room & Span & Layout & Keys & Init & Finish).
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop
(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To) Body ltac:(lia) Msg Room Span Layout Keys Init)as(End & Keep).
destruct(Finish End)as((Returned & Scan) & Carry & Tail).
split.
{ apply Carry;exact(PL Low en mid frame packet stop (Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)
Body ltac:(lia) Msg Room Span Layout Keys Init End
(payment_prefix_links s en bs tx msg fence first packet stop owns Tables Layout Links)). }
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.

End Wrapper.
End Qz349c.

Module Qz349d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qzd80 Qzd77 Qz12c Qzb Qz190f Qzd7d Qz186a Qz2d81 Qz26 Qz1e Qz34b Qz2004 Qzdde Qz2d83 Qz348 Qz1757 Qz1e3a Qz2de5 Qz2de4 Qz2ef Qz7ca Qz1d0 Qz3487 Qz3489 Qz3499 Qz3488 Qz2ded Qz1839 Qz18d5 Qzd8c Qz1db Qzf Qz15 Qza01 Qz1a0 Qz1755 Qz1869 Qz18c4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz349a Qz18d2 Qz257 Qz9af Qzff3 Qzd6e Qz19c3 Qzf20.

Import alignment.
Definition payment_children_for {F}(start:state 64 F) (lower:N)(bo arr pl rows n bs ws:word 64)
(sc:state 64 F) (sc_ls:fmap mlstring (panSem.v 64)) (result:state 64 F) (value:panSem.v 64)
(obligation:state 64 F->word 64->word 64->word 64->word 64->word 64->word 64->N->word 64->word 64->(word 64->N->Prop)->(word 64->Prop)->Prop):=
let site:=sc in let ls:=sc_ls in let ret:=result in let val:=value in
forall key msg ptr tx log buf dir floor fence first,
let entry:=set_locals ls(dec_clock site)in
let owns:=with_sender (with_receipt_region(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(block_key_address bs)arr) key in
has_word site(strlit "sender")key ->gas_cell site msg 16=Word key ->aligned 3 key ->
reached Qz15.entry_call start invoke_message site ->
Qz1d0.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
evaluate(message_wrapper,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->
wrapper_entry_layout bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->
creation_journal_names site log /\creation_journal_bounds bs tx log bo arr floor ->
message_tables_owning entry bs tx msg fence first owns ->cold_message_rows site bs tx fence ->storage_before site tx fence ->beneficiary_position site bs bo ->
wrapper_scan_seed site bs pl rows n bo arr tx log buf ws dir floor fence ->
warmed_message_tables site msg fence first ->Qz2004.message_sender_region site bs tx msg fence first ->(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg fence) ->
((ptr<>n2w 0 ->gas_cell site msg 32=Word ptr) /\(ptr=n2w 0 ->created_warm_key_range site msg msg)) ->
(ptr=n2w 0 \/sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs) ->
obligation entry ptr msg tx log buf dir floor fence first owns (beneficiary_watch site).

Import Qz349c Qz18b3 Qz18b7.
End Qz349d.

Module Qz349e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qzd80 Qzd77 Qz12c Qzb Qz190f Qzd7d Qz186a Qz2d81 Qz26 Qz1e Qz34b Qz2004 Qzdde Qz2d83 Qz348 Qz1757 Qz1e3a Qz2de5 Qz2de4 Qz2ef Qz7ca Qz1d0 Qz3487 Qz3489 Qz3499 Qz3488 Qz2ded Qz1839 Qz18d5 Qzd8c Qz1db Qzf Qz15 Qza01 Qz1a0 Qz1755 Qz1869 Qz18c4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz349a Qz18d2 Qz257 Qz9af Qzff3 Qzd6e Qz19c3 Qzf20.

Import alignment.

Import HostMemory.
Import Qz349d Qz30f0 Qz348a Qz3119 Qz30e8 Qz30ea Qz45e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition wrapper_cache_cases (start:S) lower bo arr pl rows n bs ws site ls ret val:=
payment_children_for start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
creation_cache site bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start entry bs arr ->entry_cache start ret bs arr).
End Qz349e.

Module Qz349f.
Import Qz1e3.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz505 Qza1 Qz489 Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1003 Qz9e8 Qz348 Qz1e2.
Import Qzff3 Qzc4 Qzd6 Qz257 Qz34b Qz7ce.
Import Qz1d4.
Import Qzb4 Qz1006 Qz1855 Qz78e.
Import Qz2a08 Qz14c9 Qz7b1 Qz7d9 Qzffd.
Import Qz350 Qz50f Qze80 Qz9cb Qze7d Qz4b6 Qz351 Qz509 Qz2be Qz9b0 Qz5d5 Qz2222.
Import Qz250 Qz9aa Qzc41 Qza14 Qz2a09 Qz188d Qz10d5 Qz822 Qz2c1 Qz311 Qz24e.
Import Qz29fe Qz7b0 Qz7af Qza0 Qzc7.
Theorem system_route_earlier_word {F}(start w t:state 64 F) lower bo cell rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->w2n cell+8<=w2n bo+88 ->
reached Qz15.entry_call start system_route w ->FLOOKUP(globals w)(strlit "bo")=Some(ValWord bo) ->
evaluate(system_route,w)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall en z out,(forall msg,has_word w(strlit "m")msg ->has_word en(strlit "msg")msg) ->state_frame en=state_frame w ->reached system_route w message_wrapper en ->reached Qz15.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
memory z cell=memory en cell) ->
(forall en z out u v,reached system_route w system_incorporate_then_mark u ->reached Qz15.entry_call start message_wrapper en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),z) ->
reached Qz15.entry_call start system_incorporate_then_mark u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
has_word u(strlit "out")out ->w2n cell+8<=w2n out ->evaluate(system_incorporate_call,u)=(None,v) ->lower<=clock v ->
memory v cell=memory u cell) ->
memory t cell=memory w cell.
Proof.
intros M B U P Small Root Name Run Time Wrapper Merge.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Self:reached system_route w system_out_bind w)by(apply reached_root).
change(evaluate(system_out_bind,w)=(Some(panSem.Return rv),t))in Run.
assert(Binding:system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail)by reflexivity;rewrite Binding in Self,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Self Run)as(vs & body & ls & rt & val & z & last & Args & Look & En & Call & Post & Tail & Frame & Clock).
destruct route_callers as(_ & _ & _ & _ & Fn & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock w))in *.
destruct(message_buffer_allocated en z val C Call)as(out & -> & Heap & _).
set(u:=set_var(strlit "out")(ValWord out)(set_locals(locals w)z))in *.
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(pre & Skip & Suffix).
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Local:reached system_route w system_incorporate_then_mark u)by(eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Here:reached Qz15.entry_call start system_incorporate_then_mark u)by(exact(reached_trans _ _ _ _ _ _ Root Local)).
rewrite system_incorporate_shape in Suffix.
destruct(returning_sequence system_incorporate_call _ _ _ _ eq_refl Suffix)as(v & Inc & Mark).
assert(AtMark:reached Qz15.entry_call start system_mark_dec v)by(rewrite system_incorporate_shape in Here;eapply reached_child;[exact Here|eapply seq_right_run;exact Inc]).
pose proof(evaluate_clock _ _ _ _ Mark)as Cm;pose proof(evaluate_clock _ _ _ _ Inc)as Ci.
assert(Tz:lower<=clock z)by(change(clock v<=clock z)in Ci;lia).
destruct(block_record_before_message start en lower M B U P (reached_trans _ _ _ _ _ _ Root En) ltac:(pose proof(evaluate_clock _ _ _ _ Call);lia))as(b & h & Bo & Hp & Room).
change(FLOOKUP(globals w)(strlit "bo")=Some(ValWord b))in Bo;rewrite Name in Bo;injection Bo as <-.
rewrite Heap in Hp;injection Hp as <-.
assert(O:has_word u(strlit "out")out)by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ov:has_word v(strlit "out")out).
{ destruct(ordinary_call_exit _ _ _ _ _ Inc Logic.I)as(x & q & l & sh & value & end_ & _ & _ & _ & _ & ->);exact O. }
assert(Older:w2n cell+8<=w2n out).
{ lia. }
pose proof(system_mark_return_preserves_earlier start v last lower out _ rv M B U P AtMark Ov Older ltac:(lia) Mark)as Clean.
change(memory t cell=memory w cell).
rewrite(f_equal (fun s=>memory s cell) Frame : memory t cell=memory last cell),Clean.
rewrite(Merge en z out u v Local (reached_trans _ _ _ _ _ _ Root En) Call Here eq_refl eq_refl eq_refl O Older Inc ltac:(lia)).
assert(Arg:forall msg,has_word w(strlit "m")msg ->has_word en(strlit "msg")msg).
{ intros msg LocalMsg;cbn [extra.OPT_MMAP eval]in Args;rewrite LocalMsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _;reflexivity|discriminate Look]. }
exact(Wrapper en z out Arg eq_refl En (reached_trans _ _ _ _ _ _ Root En) Call Tz Name).
Qed.
End Qz349f.

Module Qz34a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz45e Qz9fa.
Import Qza02 Qzcbc Qz7a6 Qz7a5 Qz9fb Qz342 Qz9f7 Qz34e Qz2c1.
Import Qzcff Qzcfe Qz9d3 Qz9d1 Qz5d1 Qz9d4 Qz9b0 Qzcac.
Local Opaque functions keeps_key Qz257.entry_ok after_fork_routine forallb.
Import Qzd1a Qz112f Qzcf9 Qzcfb Qza0 Qzcfe.
Theorem installed_system_target_before_block input ctxt s0 k sys ptr key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord ptr) ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Member Target;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_target input ctxt s0 k st key D Visit Member)as(bs & p & B & P & Fit).
pose proof(path_code _ _ C _ _ Visit)as Cs;destruct(system_target_frames key Member)as(Stable & _ & Kept & _).
rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as <-.
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From));exact B|exact Fit].
Qed.
Definition previous_system_target_checked key:=
keeps_key key after_fork_routine(function_body guestFn_process_unchecked_system_transaction) &&
keeps_key key after_fork_routine after_beacon && keeps_key key after_fork_routine after_history.
Example previous_system_target_checks:forallb previous_system_target_checked system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
End Qz34a0.

Module Qz34a1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz15 Qzf Qzd Qz1d0 Qz1e Qz2ef Qz9b Qz1a0 Qz84b Qz847 Qz849 Qz848 Qz89e Qz89f Qz9ab Qz9ad Qz9ae Qzc7 Qz1bd Qz822 Qz9aa Qz9a8 Qza0 Qzb Qzb0 Qz7f3 Qz9c9 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9ca Qz818 Qz5bd.
Import Qz1dd Qz1e3 Qz19f Qz81f Qzaf9 Qz9cb Qz350.
Import Qzafa.
Import Qzafb Qzafc Qz9cc.
Import Qz353 Qz351 Qz9cd Qz257 Qz989.
Import Qz5e2 Qz7ad Qz7ca Qz30c Qzd0c Qz9d9 Qzd0d Qzd0e Qzd0f Qzd10 Qz432 Qzd11 Qz9d8 Qz9e8 Qz9f8.
Import Qzd04 Qzd13 Qzafd Qz84f.
Import Qzb14 Qz9db.
Import Qzd03.
Import Qza03 Qzcf4.

Import Qzd14 Qza02 Qz45e.
Theorem system_marks_earlier_word {F}(start sys mid mark after second done_:state 64 F)target cell lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz9ab.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
state_frame second=state_frame after ->has_word second(strlit "addr")target ->evaluate(mark_read_call 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at second hp ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock sys ->
112<=w2n owner ->88<=w2n cell ->w2n cell+8<=w2n owner ->memory done_ cell=memory sys cell.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_call_block_frame start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(first_account_mark_globals start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
pose proof(first_account_mark_block_frame start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0048.Qzafb.confined_first_rows start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(heap_ptr_at(state_frame second)hp)in H;rewrite Frame in H;change(heap_ptr_at after hp)in H;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto) ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
assert(F2:older_words second done_ base).
{ apply(live_account_mark_older_words second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact H|change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_ & _ & _ & K0);destruct F1 as(_ & _ & _ & K1).
rewrite(F2 cell Above Below);change(memory(state_frame second)cell=memory sys cell);rewrite Frame;change(memory after cell=memory sys cell).
rewrite(K1 cell Above Below);change(memory(state_frame mark)cell=memory sys cell);rewrite E;exact(K0 cell Above Below).
Qed.
End Qz34a1.

Module Qz34a2.
Import Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qz114d.
Import Qz34a1.
Theorem returning_system_lookup_earlier_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists st last rv target tx log builder,has_word sys(strlit "target")target /\memory st cell=memory sys cell /\reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init CellLo CellOld;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0048.Qzafb.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto) ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
destruct(second_mark_reached_lookup _ _ after result owner tab target value AfterAt (proj1 Ma) Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
assert(Gs:active_block_transaction_tables second bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(mark_active_address second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia) SecondAddr Second)as(Post & Keep).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h & old & fresh & Hp & Al & FitHeap & TxGap & _ & _ & Tx & _).
assert(KeepWord:memory st cell=memory sys cell)by(exact(system_marks_earlier_word start sys mid mark after second st target cell lower tx h M (declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) ltac:(lia) ltac:(lia) ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High (conj Post (ex_intro _ result (conj Final Cont)))))))))).
Qed.
End Qz34a2.

Module Qz34a3.
Import Qzd77.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qz112f Qzaff Qz5d1 Qz1db.
Import Qz9d5 Qz9d1.
Theorem active_block_lookup_installed_word input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
active_block_transaction_tables st bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->w2n cell+8<=w2n bs ->memory last cell=memory st cell.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Member Bound CellOld.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(memory(state_frame last)cell=memory st cell);now rewrite Eq.
- assert(MarkG:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(mark_active_block_read en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin & Kept).
assert(Gw:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(allocated_system_lookup_word start sys key M (declaration_base _ _ _ D) Sys Member)as(p & post & nib & _ & Nib & Nlo & Sp & _ & Post & Look & _);rewrite Bound in Look;injection Look as <-.
assert(88<=w2n cell)by(assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) (function_body guestFn_process_unchecked_system_transaction) sys after_block_read before Cs ltac:(vm_compute;reflexivity) AtW)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post));exact Nib. }
destruct Gw as(hp & old & fresh & Hp & _ & Hi & BsFit & TxFit & _).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ cell=memory before cell).
{ apply(witness_word_kept before done_ cell rv (path_code _ _ (proj1 M) _ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib cell lower rv D Root Hp Hi ltac:(lia) N Nlo Sp U P Read ltac:(lia)). }
change(memory(state_frame last)cell=memory st cell);rewrite Exit;change(memory done_ cell=memory st cell);rewrite W.
change(memory(state_frame before)cell=memory st cell);rewrite Next;change(memory fin cell=memory st cell).
rewrite(Kept (n2w 88)(w2n bs+80-88)cell);[change(memory(state_frame en)cell=memory st cell);now rewrite Entry|left;unfold withdrawal_block_regions;right;right;right;right;right;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End Qz34a3.

Module Qz34a4.
Import Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qz114e Qz114f Qz1150 Qzd02.
Import Qz34a2 Qz34a3 Qz9d1.
Theorem returning_system_code_installed_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists lookup codefin cv target tx log builder,has_word sys(strlit "target")target /\memory codefin cell=memory sys cell /\reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables lookup bs pl rows n bo arr tx log builder /\after_code_constructor sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder Member Bind Small CellOld.
destruct(returning_system_lookup_earlier_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell D At U P Cut Run Base Bs Init Small CellOld)
as(st & last & rv & target & tx & log & builder & Target & Word & Site & Read & Enough & Addr & KeyEnd & Low & High & G & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia) Read End)as After.
assert(Gr:active_block_transaction_tables result bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt) Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 Qz9fa.block_pointer_after_init) (function_body guestFn_process_unchecked_system_transaction) sys _ lookup (proj1(path_mapped _ _ _ _ M At)) eq_refl CodeAt)). }
assert(Gl:active_block_transaction_tables lookup bs pl rows n bo arr tx log builder).
{ apply(active_table_frame result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & Bval & Buf).
rewrite Bn,B in Bval;injection Bval as <-.
assert(Back:memory codefin cell=memory sys cell).
{ rewrite(active_code_operand lookup codefin bs pl rows n bo arr tx log builder cv cell (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At CodeAt)) Gl Buf BlockOrder KeyEnd Code ltac:(lia) ltac:(lia)),(Keep cell ltac:(lia));change(memory(state_frame result)cell=memory sys cell);rewrite Final;change(memory last cell=memory sys cell).
rewrite(active_block_lookup_installed_word input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell D At Site U P G Floor Addr Low ltac:(lia) Read End Member Bind CellOld);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End Qz34a4.

Module Qz34a5.
Import Qzd80 Qzd7c Qzdfe.
Import Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze76 Qze7d Qze7e Qze80 Qze81 Qze85 Qzd02 Qz350 Qz4b6.
Import Qze13.
Import Qz1151 Qz110d Qz1152 Qzcf9 Qz9cb.
Import Qz34a4 Qz9d1.
Theorem returning_system_wrapper_installed_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log builder target,has_word sys(strlit "target")target /\memory wrapper cell=memory sys cell /\gas_cell wrapper msg 24=Word target /\reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld.
destruct(returning_system_code_installed_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell D At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld)
as(lookup & codefin & cv & target & tx & log & builder & Target & Word & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(active_code_return lookup codefin bs pl rows n bo arr tx log builder cv (path_mapped _ _ _ _ Ms CodeAt) Group Buf Lo End Code)as Fin.
assert(Gr:active_block_transaction_tables ready bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.
pose proof(reached_return_time _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(recover_relative_route _ _ _ _ (function_body guestFn_process_unchecked_system_transaction) start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M) At W)as(par & Self & Path).
pose proof(system_body_same_entry sys par (proj1 Ms) Self)as <-.
assert(Twarg:has_word wrapper(strlit "target")target)by(unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Target).
pose proof(system_message_target_binding start wrapper msg target lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name Twarg)as To.
pose proof Gr as(h0 & o0 & f0 & Ptr0 & _ & _ & BsFit & TxFit & _);unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep cell ltac:(lia));change(memory(state_frame ready)cell=memory sys cell);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj (conj Lo End) Floor)|].
split;[exact(frame_block_tables ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(install_message_tables ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qz34a5.

Module Qz34a6.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd72 Qza0.
Import Qza01.
Import Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzd76.

Import Qzd78 Qzd73 Qzd71 Qzc44 Qzd81 Qzc45 Qz9e1 Qz849 Qzd77 Qzcf9 Qzcfb Qzcfa Qz87a Qz87e Qz7ca Qze5e Qzf12 Qz819 Qza0c Qz3c6.

Import alignment.
Import Qzd7e Qzdff Qzd79 Qzd14 Qz9ca Qz9ab Qz89e Qzd76.
Import Qzc42.



Import Qz2a06 Qz9cc Qz2a05 Qzcf8 Qzd0f Qze76.

Import Qzd2e Qzd22 Qzd10 Qz2a07 Qzff3 Qz29f6.



Import Qze80 Qz9cb Qze7d Qz350 Qz9aa.

Import Qz9f1 Qz7b0 Qz7af Qz348.
Import Qz1008.
Import Qz114a Qz9c9 Qz10f8 Qz250 Qz2c1 Qzb0 Qz822 Qzc7 Qz19bd.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Definition after_code:=match body with Seq _(DecCall _ _ _ _ tail)=>tail|_=>panLang.Skip end.
Local Lemma system_two_ticks {F}(en z:state 64 F)rv:
evaluate(body,en)=(Some(panSem.Return rv),z) ->clock z+2<=clock en.
Proof.
intros Run.
change(evaluate(Seq early_fresh (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]after_code),en)=(Some(panSem.Return rv),z))in Run.
destruct(returning_sequence early_fresh _ en z rv eq_refl Run)as(mid & Fresh & Rest).
pose proof(returned_discard_has_clock _ _ _ _ Fresh)as Nz.
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & sh & v & last & _ & _ & Call & _ & Eq).
pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock last<=clock en-1)in T.
assert(Tm:clock mid=clock last)by(rewrite Eq;reflexivity).
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Rest)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(args & p & locals0 & shape & val & result & finish & _ & _ & Code & End & ->).
pose proof(evaluate_clock _ _ _ _ Code)as Tc;change(clock result<=clock mid-1)in Tc.
pose proof(evaluate_clock _ _ _ _ End)as Te;change(clock finish<=clock result)in Te.
change(clock finish+2<=clock en);lia.
Qed.
End Qz34a6.

Module Qz34a7.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qzcf9 Qzcf0.
Local Definition beacon_invocation_mark(p:prog 64):=match p with
|panLang.Call _ f (Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") && bool_decide(k=strlit "beacon_roots_address")
|_=>false end.
Local Example beacon_invocation_parent:unique_route[seq_first]beacon_invocation_mark beacon_call_site beacon_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem direct_beacon_call_origin {F}(start b:state 64 F):
code start=guest_table ->reached Qz15.entry_call start beacon_call b ->reached Qz15.entry_call start beacon_call_site b.
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ beacon_invocation_parent C At)as(s & P & q & u & [= <-] & E & _ & <-).
rewrite(proj1 beacon_call_shape)in E.
destruct(seq_child_cases _ _ _ _ _ E)as[(_ & ->)|(Bad & _)];[exact P|discriminate Bad].
Qed.
End Qz34a7.

Module Qz34a8.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzd78.
Import Qz17ea Qze8d.
Import Qz17eb Qz34a6 Qz114a.
Theorem prepared_at_direct_beacon input ctxt s0 k b en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)en ->
clock en=clock b-1 ->lower<=clock en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists bo,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\prepared_system_entry en bo.
Proof.
intros D start Visit At Tick Cut Prior Saved.
destruct(initialized_first_system_tables input ctxt s0 k en lower D (reached_trans _ _ _ _ _ _ Visit At) Cut Prior Saved)
as(b' & first & bo & B & F & Bo & Tables & [Same|Later]).
- subst first;exists bo;auto.
- assert(b'=b)by(exact(unique_beacon_call_state start b' b (evaluate_decls_functions _ guestAst s0 D) B Visit));subst b'.
destruct Later as(v & mid & tail & Call & Frame & Ct & R & Path).
pose proof(Qz34a6.system_two_ticks first mid v Call).
pose proof(path_clock_bound _ _ _ _ F);pose proof(path_clock_bound _ _ _ _ Path);lia.
Qed.
Import Qz34a7.
End Qz34a8.

Module Qz34a9.
Import Qz15aa Qz114a.
Import Qzd80 Qzd7c Qzdfe.
Import Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qzd1a Qz822.
Import Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze76 Qze7d Qze7e Qze80 Qze81 Qze85 Qzd02 Qz350 Qz4b6.
Import Qze13.
Import Qz96 Qzd69 Qzd71.
Import Qzd81 Qzf2c Qz9f1 Qz7b0 Qz7b1 Qz993 Qz377.
Import Qz349f Qz34a0 Qz9d1 Qz112f Qz17ea Qz34a5.

Import Qz7b2.

Import Qz9d3 Qzcfe Qz34a8 Qz3497.
Import Qzcf9 Qzcf0 Qzd Qzcfb Qz45e Qzcfa Qz2ac3 Qz1e Qz19ba Qz7ca Qz1dd Qz1d0 Qza0 Qz10f8 Qz30f0 Qz3174 Qz3492 Qz1e3 Qzf Qz15 Qz1f70 Qz2df4 Qz2df8 Qz19c0 Qz1e2.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


Import Qz4b6 Qz350 Qz4b5 Qz168c Qz168d Qz101a Qz101c Qz1020 Qz101d Qz101f Qzd9b Qz4b1 Qz4b2 Qz34b Qz30f.
Import Qz2a32.
(* Both writes are scoped to this particular completed beacon call. *)
Definition beacon_target_writers (start b:state 64 HostMemory.HostMemory) lower :=
forall ls rv fin,let sys:=set_locals ls(dec_clock b) in
system_call_entry beacon_args b sys ->reached Qz15.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
forall bo key cell,FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
prepared_system_entry sys bo ->List.In key system_target_globals ->
FLOOKUP(globals sys)key=Some(ValWord cell) ->
(forall pl,has_word b(strlit "pl")pl ->w2n cell+16<=w2n pl) ->
pm_callbacks start sys lower cell /\
(forall u v,reached body sys system_incorporate_then_mark u ->
evaluate(system_incorporate_call,u)=(None,v) ->memory v cell=memory u cell).
End Qz34a9.

Module Qz34aa.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qz112f Qzaff Qz5d1 Qz1db Qz9f8 Qzd22 Qzd2e Qz1a0 Qz9b Qzd0f Qz9cc Qz257 ProtectedGlobal Qzb Qz7ca Qz26 Qz45f Qza0 Qz1e3 Qz15 Qz1e Qzf Qzd Qz1dd Qz1d0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz15aa Qz114a Qzcf0 Qzd5b Qz45e.
Import Qz9d1 Qz34a0.

(* The installed slot can belong to a later call. Its name is already
   bound at the earlier system entry. *)
Theorem installed_word_floor input ctxt s0 k sys key cell p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
reached body sys p s ->exists nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) /\
w2n nib+64<=w2n cell /\w2n sponge_frontier<=w2n cell.
Proof.
intros D start Root K Bind At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(allocated_system_lookup_word start sys key M (declaration_base _ _ _ D) Root K)
as(x & post & nib & _ & Nib & Nlo & Sp & _ & Post & Lookup & _).
rewrite Bind in Lookup;injection Lookup as <-.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body sys p s Cs ltac:(vm_compute;reflexivity) At)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post)).
exact Nib.
Qed.

Theorem installed_word_witness input ctxt s0 k sys key cell lower en last hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached body sys after_block_read en ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n cell+8<=w2n hp ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
memory last cell=memory en cell.
Proof.
intros D start Root K Bind U P At Hp Top Room Run Time.
destruct(installed_word_floor input ctxt s0 k sys key cell _ en D Root K Bind At)
as(nib & Nib & Lo & Sp).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Site)as C.
apply(witness_word_kept en last cell rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib cell lower rv D Site Hp Top Room Nib Lo Sp U P Run Time).
Qed.
End Qz34aa.

Module Qz34ab.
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
Import Qz157b Qz1580 Qz157d Qz150d Qz1564 Qzd7f Qzd77 Qz112f Qzd1a Qz9cb Qz9ab Qze76 Qzc41 Qz1581 Qz1582 Qz11 Qz45e Qz2be Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz2c1 Qz7ca Qzb Qza01 Qza0 Qz26 Qz45f Qz1493 Qze13 Qz9af Qz9cc.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz15ab Qz15af Qz15b0 Qz15b3 Qzd71 Qzd5b Qz819 Qzd79 Qza01 Qz84f Qz1a0 Qz96 Qzcf0 Qzd2e Qzd22 Qz9f8.
Import Qz30c.
Import Qz34aa Qz9d1 Qzd78.
Theorem ext_code_keeps_installed input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
reached body sys ext_body en ->has_word sys(strlit "target")target ->has_word en(strlit "addr")target ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->
sourceBase<=w2n target ->w2n target+20<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall name,List.In name system_target_globals ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory last cell=memory en cell.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut name Member Bind.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(installed_word_floor input ctxt s0 k sys name cell ext_body en D Root Member Bind Visit)
as(nib0 & N0 & Nlow & Sponge).
destruct Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner' & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(W:contained_word base len cell).
{ unfold contained_word,len,base;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia. }
assert(Apart:w2n cell+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n cell)by(left;lia).
refine(proj2(output_active_catalog_ext_code_regions bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv (fun st=>memory st cell=memory en cell) D Out Ext (conj Tables Cat)
Floor ltac:(lia) Low Near Addr U P (fun x y Keep Seen=>eq_trans(Keep base len cell R W Apart)Seen) eq_refl _ Run Cut)).
intros v z ret AtV (Group & _) TimeZ Witness Seen.
destruct Group as(h & os & fs & Hp & _ & High & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len (or_introl R))as(_ & _ & Top).
pose proof(reached_trans _ _ _ _ _ _ Visit AtV)as AtW.
refine(eq_trans _ Seen).
exact(installed_word_witness input ctxt s0 k sys name cell lower v z h ret
D Root Member Bind U P AtW Hp High ltac:(unfold contained_word in W;lia) Witness TimeZ).
Qed.
End Qz34ab.

Module Qz34ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1580 Qz157d Qz1564 Qzd7f Qzd77 Qze8c Qzea4 Qz79a Qze8f Qzde9 Qze93 Qz9cb Qz136 Qz1bd Qz36b Qz2be Qz45e Qza01 Qz12c Qza0 Qz2c1 Qz7ca Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qzd80 Qzebd Qz1593 Qz1578 Qzecc Qz1567 Qz96 Qz956 Qze9e Qz876 Qz79c Qz37d Qz257 Qzd8c Qze13 Qzd79 Qz209 Qzd8a Qz80b Qz819 Qzd7b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz1594 Qz15b4 Qz15af Qzcf0 Qz150d.

Import Qz34ab Qz9d1.
Theorem dispatch_installed_prefix input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
gas_cell s msg 24=Word target ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
reached Qz15.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(leaf_table_slot post msg 152 first /\message_warm_handle post child msg) /\
message_tables_owning post bs tx msg fence first owns /\
forall name,List.In name system_target_globals ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory post cell=memory s cell.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & recipient & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
rewrite TargetWord in Word;injection Word as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ target rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx target 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(base & len & Region & W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef target lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)|].
assert(Handles:leaf_table_slot post msg 152 first /\message_warm_handle post child msg).
{ assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
-
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
}
split;[exact Handles|split;[exact FinalTables|]].
intros keyName Member BindCell.
pose proof(message_group_block_rows ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(withdrawal_catalog_before_forget ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Before)as Scans.
pose proof(ext_code_keeps_installed input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val
D Beacon PlLocal Out Sys (reached_trans _ _ _ _ _ _ Dispatch Visit) TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia) U P Call Cut keyName Member BindCell)as Saved.
change(memory(state_frame post)cell=memory s cell);rewrite Frame;change(memory ef cell=memory s cell);rewrite Saved.
change(memory(state_frame ent)cell=memory s cell);now rewrite En,Same.
Qed.
End Qz34ac.

Module Qz34ad.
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
Import Qz1590 Qz1592 Qz1567 Qzebd Qze13 Qzecd Qz79a.
Import Qz15ba Qz1150 Qz1580 Qz1493 Qz84f.
Import Qz158f Qz156d Qzafe Qzc41 Qz1487 Qz45f Qzdfd Qzdfe Qzb1 Qza27.
Import Qz15b9.
Import Qz1578 Qz158d Qz158e Qzd80 Qzecc Qzea5 Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd7f Qz1532 Qz1508 Qza01 Qz9cc Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz7ca Qz2c1 Qz1dd Qz2ef Qz1e3.
Import Qzcf0 Qz15b8 Qz15ab Qzd22 Qzd2e Qz30c Qzd78 Qzd79 Qz11.
Import Qzd77.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Import Qz9d8 Qz819 Qz818.
Import Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qza1 Qz1dd Qz2ef Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84 Qzd7f Qza01.
Import Qze85.
Import Qz15bb Qz15ba Qz15b9 Qz1150 Qzd79 Qzd78.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
(* P5 (A): the owned-word lookup lemmas with the region widened to plus_tx_record, which covers (tx,72). *)
Import Qz26ed Qz34aa Qz9d1.

Theorem installed_optional_word input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->contained_word base len a ->(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a)) ->
reached Qz15.entry_call start output_init out ->reached output_init out opt s ->
reached Qz15.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
refine(owned_optional_catalog_word bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv base len a Owned Word (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof Group as(h0 & os & fs & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Region)as(_ & _ & Top).
destruct Low as(name & Member & Bind).
exact(installed_word_witness input ctxt s0 k sys name a lower en last h0 v
D Sys Member Bind U P AtW Hp Hi ltac:(destruct Word;lia) End Ct'). }
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem installed_account_word input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->contained_word base len a ->(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a)) ->
reached Qz15.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Zw:Catalog z /\memory z a=memory s a).
{ apply(installed_optional_word input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a
Cover CellFit BufFit KeyFit D Owned Region Word Low Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z & Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Lift:Catalog mid /\memory mid a=memory b a ->Catalog t /\memory t a=memory s a).
{ intros [Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(state_frame t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj B eq_refl)].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
2:{ pose proof Group as(h0 & os & fs & Hp0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as <-.
destruct(Bounds base len Region)as(_ & _ & Limit);apply Keep;destruct Word;lia. }
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_before b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.
Theorem installed_ext_code_word input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->contained_word base len a0 ->(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a0)) ->
(w2n a0+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a0) ->
reached Qz15.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(MidWord:Catalog mid /\memory mid a0=memory s a0).
{ apply(installed_account_word input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0
Cover CellFit BufFit ltac:(lia) D Owned Region Word Low Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(output_storage_key_binding input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(active_code_region_operand_tx code_entry post bs pl rows count bo arr tx log (BuilderKeyBuffer buf) v a0
(path_mapped _ _ _ _ Mo Full) Active Sk ltac:(lia) ltac:(lia) CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Result.
change(memory(state_frame t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End Qz34ad.

Module Qz34ae.
Import Qze11 Qzea5 Qzd80.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzea6 Qzea7 Qzdfd Qze13 Qzea8 Qzd0e Qzcf7 Qzd02 Qze7b Qze0e.
Import Qz822.
Import Qzd8c Qzd7d Qzea9 Qze98 Qzeaa Qz918 Qze02 Qzeae Qze9d.
Import Qzeb6 Qzecd Qzebd.
Import Qzebc.
Import Qzd77 Qz36b Qz7a1 Qz4f8 Qz15bb Qz15bc Qz1567 Qz1578 Qzd9f Qz79a Qze9e Qzed3 Qzcf0 Qzd78 Qz136 Qzeb3 Qz12c.
Import Qz34ad Qz9d1.
Theorem delegated_return_installed input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:
let owns:=add_interval parent key stop in
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b0 ->has_word b0(strlit "pl")pl ->has_word sys(strlit "target")target ->
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch dispatch_copy_rest copied ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
active_child dispatch child ->handler_frame_cells child ->frame_record child ->gas_cell dispatch child 112=Word msg ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
has_word copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
leaf_table_slot copied msg 152 first ->message_warm_handle copied child msg ->
message_tables_owning copied bs tx msg fence first owns ->withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->contained_word base len a ->
(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a)) ->(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->
88<=w2n a ->w2n a+8<=w2n msg ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab & Ec & Wc & Fd);rewrite(proj2 First)in Fd;injection Fd as <-.
assert(Slot:leaf_table_slot copied child 168 first)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
pose proof Group as(h & old & fresh & warm & Hp & _ & Max & BsEnd & TxEnd & GapF & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall (b:word 64) len,b=n2w 88 /\len=w2n msg-88 ->88<=w2n b /\24<=len /\w2n b+len<=w2n first /\w2n b+len<=scratchStart).
{ intros b len0 [-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n sponge_frontier)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop parent Al Gap)]).
destruct(finished_warming_catalog_words copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _
(fun b len Own=>or_introl(Cover b len Own)) Mc Fr K Ec Slot First Group Catalog (proj1 Query)(proj2 Query) Obs Run)
as(warmed & fin & Warm & TailRun & Back & Kw & Gw & Cw & WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(reached_trans _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last0 & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(entry_state:=ex)in * end.
assert(Tm:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) entry_state)
by(exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) warmed entry_state eq_refl(conj Gw Cw))).
pose proof(installed_ext_code_word input ctxt s0 k out sys dispatch entry_state ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)base len a
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf Early Arr Order D (or_introl(Cover base len(or_introl(or_introl Region)))) (or_introl Region) Word Above Apart Out Sys Scope
(reached_trans _ _ _ _ _ _ At Entry) Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in * end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a (memory post_state a) Me Ev Cells Link _ _ post_state _ last0 (reached_trans _ _ _ _ _ _ At Resume) eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(state_frame last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep (n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz34ae.

Module Qz34af.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1580 Qz157d Qz1564 Qzd7f Qzd77 Qze8c Qzea4 Qz79a Qze8f Qzde9 Qze93 Qz9cb Qz136 Qz1bd Qz36b Qz2be Qz45e Qza01 Qz12c Qza0 Qz2c1 Qz7ca Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qzd80 Qzebd Qz1593 Qz1578 Qzecc Qz1567 Qz96 Qz956 Qze9e Qz876 Qz79c Qz37d Qz257 Qzd8c Qze13 Qzd79 Qz209 Qzd8a Qz80b Qz819 Qzd7b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz1594 Qz15b4 Qz15af Qzcf0 Qz150d.

Import Qz15b5 Qz15b6 Qz15bd Qz15b0 Qz1580 Qz1493 Qzd9f Qz4f8 Qz45f.
Import Qz34ac Qz34ae Qz9d1 Qzd78.
Theorem dispatch_keeps_installed input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
gas_cell s msg 24=Word target ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
reached Qz15.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
forall name,List.In name system_target_globals ->FLOOKUP(globals sys)name=Some(ValWord cell) ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n msg ->memory t cell=memory s cell.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time name Member Bind Sp Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Ms);apply(scalar_frame_access s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(dispatch_installed_prefix input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns
D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)
as(post & last & val & Next & Tail & End & Msg & Code & Gr & Cat & (Slot & Wh) & Ready & Prefix).
pose proof(reached_return_time _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(state_frame t)cell=memory s cell);rewrite End;change(memory last cell=memory s cell).
rewrite <-(Prefix name Member Bind).
refine(catalog_words_through_delegation start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
(fun x=>x=cell) M (declaration_base _ _ _ D) Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia) _ cell eq_refl Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L;subst x.
pose proof Prior as((Bs & PlLow & PlEnd & _) & (index & previous_heap & key0 & j & owner & tab & _ & Key0 & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ & _).
destruct(output_storage_key_binding input ctxt s0 k out _ sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key0;injection Key0 as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(Above:88<=w2n cell)by(assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
assert(W:contained_word base len cell).
{ unfold contained_word,len,base;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Apart:w2n cell+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n cell)by(left;lia).
exact(delegated_return_installed input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len cell
Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W (ex_intro _ name(conj Member Bind)) Apart Above L Copy).
Qed.
End Qz34af.

Module Qz34b0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1586 Qz158a Qz158c Qz1594 Qz150d Qz1564 Qzd7f Qzd77 Qze8c Qz9f5 Qz34c Qz79a Qze8f Qzed1 Qzedc Qzedb Qz115f Qz12c Qz36b Qz4f8 Qz7b0 Qz348 Qz2c4 Qze13 Qz2be Qz7ca Qz2c1 Qza0 Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qz159c Qz159d Qz159e Qz15a2 Qzd9f Qz45f Qz209 Qz63c Qzd80 Qzd8c Qzd7d Qz1578 Qzeb1 Qz1599 Qz1567 Qz1bd Qze9e Qzed0 Qz876 Qz956 Qz96.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz15a4 Qzdde Qz45e Qze13 Qza14.
Import Qz15a5 Qz136 Qz15a1 Qzd9f Qze16 Qz3ba Qz9b.
Import Qz15a6 Qz30c Qz15be Qz15af Qzcf0 Qz1580 Qz1493 Qz15ab.
Import Qz34af Qz9d1.
Theorem child_installed_from_execution input ctxt s0 k b out sys lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
lower<=clock(snd(evaluate(body,sys))) ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
w2n cell+8<=w2n bs ->w2n sponge_frontier<=w2n cell ->
(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord cell)) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
memory t cell=memory s cell) ->
system_child_keeps_words sys lower bs pl rows n bo arr cell(fun a=>a=cell).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell Sp (name & Mem & Bind) U P Prepared.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
refine(system_child_catalog_words_from_dispatch input ctxt s0 k sys lower bs pl rows n bo arr cell (fun a=>a=cell)
D Root U P _ _).
{ intros s t ch A E R C a Eq;cbn in Eq;subst a;exact(Prepared s t ch A E R C). }
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(system_payload_witness_geometry input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)
as(nib & Nib & Nlow & Sponge & PlLow).
intros a Eq Low;cbn in Eq;subst a.
exact(dispatch_keeps_installed input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns
D Beacon Pl Target Tgt Prior Out (reached_trans _ _ _ _ _ _ Sys Path) Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia) ltac:(lia) Cell BufFit KeyEnd ltac:(lia)
Cover Warm Catalog Leaf U P Run Cut name Mem Bind Sp Low).
Qed.
End Qz34b0.

Module Qz34b1.
Import Qz30c Qz2ef Qz2208 Qz222d Qz150d.
Import Qz26 Qz45f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qzd7d Qzd77 Qz7ca Qz2be Qz34c Qz2c4 Qzb Qz1e3 Qza0 Qzf Qzd Qz1dd Qz1d0 Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


(* Pair (account + storage index) version of ReturningSystemCatalogDriver. *)

(* Re-exports the transaction-record keep of the Publish step. *)
Import Qz2c4.
Import Qz1957.
Import Qzcf0.
(* Extract the pre-start journal seed from the prepared path and carry it
   through the actual frame_start.  Keep the resulting obligations local
   to the one run_frames invocation chosen by this beacon. *)
Import Qz2703 Qz2705 Qz2a32 Qz15a4 Qz1159 Qz2659.
Import Qz12c Qz15a5 Qza14.
Theorem system_pm_preserved input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv actual final frame message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail actual ->has_word actual(strlit "msg")message ->
evaluate(process_child_tail,actual)=(Some(panSem.Return(ValWord frame)),final) ->
w2n cell+8<=w2n message ->system_child_keeps_words sys lower bs pl rows n bo arr cell (fun a=>a=cell) ->pm_callbacks start sys lower cell.
Proof.
intros D start Out Site U P Cut Run S Cell Here Message Exec.
pose proof(returning_system_catalog_at_reserved_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S Cell)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& (address & PFields) & JournalName & TxP & HdMsg & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & WarmProcess & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz15.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_tx_rollback input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns address
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C PFields Process Time)
as(after & tailfin & AFields & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock & BelowMsg).
assert(Cs:code sys=guest_table)by exact(path_code _ _ (proj1 Mo) _ _ Site).
assert(actual=after)by(eapply unique_system_preparation;[exact Cs|eapply reached_trans;[exact Here|apply child_tail_preparation_site]|exact(reached_trans _ _ _ _ _ _ Body(reached_trans _ _ _ _ _ _ TailAt(child_tail_preparation_site after)))]).
subst actual;rewrite Tail in Exec;injection Exec as _ <-.
unfold has_word in Message,Msg;rewrite Msg in Message;injection Message as <-.
intros Low Preserve en z v Entry Eval Clock.
assert(CutTail:lower<=clock tailfin).
{ pose proof(reached_return_time _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:gas_cell after msg 24=panSem.Word target)by(rewrite MessageFields by lia;exact TargetWord).
pose proof(Preserve after tailfin child msg te tx log buf directory floor fence first target owns Cover
(reached_trans _ _ _ _ _ _ Body TailAt) Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env (FirstChild First) Handle Recipient Ga Wa ltac:(destruct Ca as(hp & parts & records & zones & CD & CT & CI & CF & Bound & Regions & Reads);exists hp,parts,records,zones;exact(conj CD(conj CT(conj (proj1 CI)(conj CF(conj Bound(conj Regions(proj1 Reads)))))))) cell eq_refl Low)as Keep.
assert(en=process)by exact(system_process_unique sys en process Cs Entry Body);subst en.
rewrite Process in Eval;injection Eval as _ <-.
change(memory(state_frame mid)cell=memory process cell);rewrite MidFrame.
exact(eq_trans Keep(BelowMsg cell Low)).
Qed.
End Qz34b1.

Module Qz34b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz1301 Qzebb.

Import Qz112f Qz9d1 Qz34a0 Qz45f.
Theorem beacon_target_catalog input ctxt s0 k b sys lower key addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
state_frame sys=state_frame b ->lower<=clock sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord addr) ->
exists bo arr pl rows n bs,has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n addr /\w2n addr+24<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs addr.
Proof.
intros D start At Sys Back Time U P Member Bind.
destruct(first_beacon_catalog input ctxt s0 k sys lower D Sys Time U P)
as(b' & first & bo & arr & pl & rows & n & bs & At' & FirstBody & Same & Which & J & W & Index &
hp & directory & parts & keybuf & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(unique_beacon_call_state start b b'(proj1 M)At At')as <-.
destruct W as(Pl & B & Lo & PlEnd & Rlo & Rend & Row & Count).
destruct(allocated_system_lookup_word start sys key M (declaration_base _ _ _ D) Sys Member)
as(x & post & nib & _ & _ & _ & Above & _ & _ & Lookup & _).
rewrite Bind in Lookup;injection Lookup as <-.
destruct(installed_system_target_before_block input ctxt s0 k sys addr key D Sys Member Bind)as(b0 & B0 & High).
change(FLOOKUP(globals(state_frame sys))(strlit "bs")=Some(ValWord b0))in B0.
rewrite Back in B0;change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord b0))in B0.
rewrite B in B0;injection B0 as <-.
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(initialized_system_key_address input ctxt s0 k first _ first D First(reached_root _ _))as(owner & Owner & Sk).
rewrite Bfirst in Owner;injection Owner as <-.
assert(KeyEnd:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof J as(h0 & key0 & log & _ & tab & _ & K & _ & _ & _ & LoLog & JEnd & OEnd & _).
rewrite Sk in K;injection K as <-;lia. }
exists bo,arr,pl,rows,n,bs;split;[exact Pl|split;[exact Above|split;[exact High|]]].
apply(prior_withdrawal_catalog_frame first b bo arr pl rows n bs addr (path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(gas_cell(state_frame first)pl 48=Word rows /\gas_cell(state_frame first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell addr Above ltac:(lia))(conj Buffer KeyReg)))).
Qed.
End Qz34b2.

Module Qz34b3.
Import Qz1a61 Qz1a60.
Import Qz2c85 Qz26ac Qz222e Qz2c78 Qz2208 Qz222d Qz34aa Qzeba Qz8a6 Qz9f8.
Import Qz26c7 Qz265b.
Import Qz26c6 Qz26ad Qz2606 Qz96 Qz166b.
Import Qz26af Qz1a15 Qz1a18.
Import Qz2673 Qzb.
Import Qz26a9 Qz2713 Qz19b9.
Import Qzfc2.
Import Qz1f73.
Import Qz13e8.
Import Qzfc5.
Import Qz1993.
Import Qz207b Qz2031.
Import Qz1990 Qz29f5.
Import Qz1a59 Qz1a4a Qz1684 Qz257 Qz13fa Qz13fc.
Import Qz1a5c.
Import Qz2b7a.
Import Qz1a5b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qzd7d Qzd8c Qzd77 Qzda3 Qz312 Qz7ca Qz2be Qz7b0 Qz34c Qz12c Qz2c4 Qzb Qzd9f Qza0 Qzf Qzd Qz1d0 Qz15.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1949.
Import Qz26fc Qz2c4 Qz312.
Import Qz1966 Qz1777.
Import Qz29f5 Qz1935 Qz206 Qz200 Qz280 Qz47c Qz1988.
Import Qzf.
Import Qz1957 Qz34c.
Import Qzcf0.
Import Qz2a52.
Import Qz1a28.
Import Qz1a18.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf20 Qz15 Qza0 Qzd Qz1d0 Qz2be.
Open Scope N_scope.
Import Qzd80 Qz12c Qzd77 Qzd7d Qzb Qz7b0 Qz1480 Qz7b1 Qz15af Qz1d0.
Import alignment.
Import Qz19d2 Qz18cb Qz7ca.
Import panLang.
Import Qz19d2.
Import Qz144c.
Import Qz1a0.

Import Qz1a57 Qz1a4f Qz1a28 Qzf20.
(* The builder account handoff with S1-S3 carried to the storage-tail entry (P2). *)

Import Qz2689.
Import Qz26d2.
Import Qz1583 Qz7ca.
Import Qz1a56.
Import list.
Import pan_commonProps.

Import Qz1a0.
Import Qz1568 Qzd80.
Import Qzb Qzd Qz1d0 Qz12c.
Import Qzf20.
Import Qzd77.
Import Base.
Import words alignment.
Import Qzd Qzb Qza0 Qz1d0 Qz1a0.


Import Qzd7d Qzd80.
Import Qz15.
Import Qz18cb Qz1480 Qzd77.
Import Qz1a28.
Import Qz268e.


Import Qz1a57 Qzf20.
Import Qz19c5.
Import Qz1a56 Qz19d2.
Import Qz26d2 Qz26d5 Qz2135.
Import Qz2689 Qz12c.
Import Qz2a35 Qz1935 Qz280 Qz19b9 Qz1a18 Qz1568 Qz118b.
Import Qz15fd.
Import Qz2ac3 Qz7af Qz7b0 Qz1583.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).


Import Qz2c1 Qz2ad4 Qz2ad8.
(* The exact first system call chooses the builder input and the actual
   exit branch. In the raised arm no storage writer premise is required. *)
Import Qz1997 Qz2a38 Qz1dd Qz1f70 Qzcf9 Qz1147 Qz2ad9 Qz150d Qz45e Qz15 Qz1e3 Qz2ef.
Import Qz26 Qz19a9 Qz1928 Qz199c Qz1a58 Qza14.
Import Qz2adc Qz45f Qz1683 Qz2ad7 Qz270a Qz270c Qz19c8 Qz89e Qz848 Qz96 Qz819.
Import Qz2add Qz1684 Qz1a48.
Import Qz2acf.
Import Qz2b7b Qz2b80 Qz26d9 Qz26d8.
Import Qza12 Qz2bca Qz280 Qz1e Qza0.

Import Qz34b0 Qz34b1 Qz15cd Qz1237 Qz1957 Qz9b Qz30c Qz2bcb Qz34b2 Qz34a9 Qz2115 Qz2c64 Qz2a33 Qz270b Qz2c4 Qz9d1.

Theorem installed_beacon_target_writers input ctxt s0 k beacon lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site beacon ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
beacon_target_writers start beacon lower.
Proof.
intros D start Beacon U P ls rv fin sys Entry Root Run Time bo0 key cell _ _ Member Bind Payload.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(beacon_target_catalog input ctxt s0 k beacon sys lower key cell D Beacon Root eq_refl Cut U P Member Bind)
as(bo & arr & pl & rows & n & bs & Local & Sp & High & Prior).
assert(Cell:w2n cell+8<=w2n bs)by lia.
destruct(protected_beacon_cases input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell)
as(after & tailfin & child & msg & before & mark & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address &
AF & TA & Msg & Warm & Journal & At & Child & Tail & Name & Inc & Mark & End & Clock & Target & Geo & Fit & Len & Cases).

destruct(beacon_caller_pair input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)
as(First & EntryFrame & Pair).
destruct Cases as
(launch & launched & head & endrun & ret & Visit & Call & Quiet & Active & Group & Head & Drive & E & Seed & HeadGroup & Joint & (Placed & BufHead & Place & (Aligned & RootFields) & SlotHead) & Orders & Marks & TimeH & Packets & Restore & Build).

assert(Watched:driver_input_word head bs pl bo cell).
{ destruct(installed_word_floor input ctxt s0 k sys key cell driver head D Root Member Bind
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as(nib & Ni & Gap & Frontier).
right;split;[exact(Payload pl Local)|split;[exact Cell|split;[exact Frontier|]]].
split;[exact(installed_target_workspaces input ctxt s0 k sys driver head key cell D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) Member Bind)|].
intros x X;rewrite Ni in X;injection X as <-;exact Gap. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Tb:lower<=clock beacon)by(pose proof(path_clock_bound _ _ _ _ First);lia).
destruct(block_entry_word start beacon lower M (declaration_base _ _ _ D) U P Beacon Tb)
as(pre & Rpre & ToB & BeB & _).
destruct(environment_locations_cut input ctxt s0 k lower D U P pre Rpre
ltac:(pose proof(path_clock_bound _ _ _ _ ToB);lia))as(be & hp & Be & _).
rewrite Be in BeB.
pose proof(beacon_env_room input ctxt s0 k beacon lower bo arr pl rows n bs cell be D U P Beacon Tb Prior BeB)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k beacon lower bo arr pl rows n bs cell be
D U P Beacon Tb Prior BeB Entry Root)as Band.
destruct(beacon_join_from_storage_words input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell (be+n2w 32)%w rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k beacon lower bo arr pl rows n bs cell be
D U P Beacon Tb Prior BeB Entry Root))as(_ & Driver & (_ & _ & _ & en & done & IncSite & Ev1 & Keep) & _).
pose proof(Driver head endrun ret (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))
Drive cell Watched)as DriveCell.
split.
- destruct(system_output_ancestor start sys sys_body (evaluate_decls_functions _ guestAst s0 D) eq_refl eq_refl Root)as(out & Out & Site).
pose proof HeadGroup as(h & _ & _ & _ & _ & _ & Hi & Tx & Fe & Fm & Mf & Top & _).
change(w2n heap_limit)with scratchStart in Hi.
apply(system_pm_preserved input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tailfin child msg
D Out Site U P Time Run Pair Cell At Msg Child ltac:(lia)).
pose proof(prior_withdrawal_catalog_pair_base sys bo arr pl rows n bs cell Pair)as S.
refine(child_installed_from_execution input ctxt s0 k beacon out sys lower bs pl rows n bo arr cell
D Beacon Local Out Site ltac:(rewrite Run;exact Time) S Cell Sp (ex_intro _ key(conj Member Bind)) U P _).
intros ready t frame Scope Ev Call0 Cut0.
destruct(actual_beacon_prepared_driver_words input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv ready t frame
D Beacon First EntryFrame Out Site U P Time Run S Cell Scope Ev Call0 Cut0)
as(x & y & r & SiteX & Ex & Back & _ & Words).
assert(x=head)by(exact(unique_system_driver sys x head
(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)
(reached_trans _ _ _ _ _ _ Scope SiteX)
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))).
subst x;rewrite Drive in Ex;injection Ex as _ <-.
change(memory(state_frame t)cell=memory ready cell);rewrite Back.
exact(eq_trans DriveCell(Words cell ltac:(lia))).
- intros u v Here Ev.
assert(u=before)by exact(incorporate_site_unique sys u before
(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root) Here Tail).
assert(u=en)by exact(incorporate_site_unique sys u en (path_code _ start (proj1 M) _ _ Root) Here IncSite).
subst en;rewrite Ev in Ev1;injection Ev1 as <-.
apply Keep;right;split;[specialize(Payload pl Local);lia|split;[exact Sp|]].
intros nib Nib.
destruct(installed_word_floor input ctxt s0 k sys key cell sys_body sys D Root Member Bind (reached_root _ _))
as(nib0 & Ni & Gap & _).
rewrite(initialized_system_nibble_origin input ctxt s0 k sys sys_body sys D Root (reached_root _ _))in Ni.
rewrite Nib in Ni;injection Ni as <-;exact Gap.
Qed.
End Qz34b3.

Module Qz34b4.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz2448 Qz12c Qz2f96 Qz2f93 Qz2f32 Qz45f Qz13e3 Qz17d9 Qz45e Qz200 Qz136 Qzfc5 Qz26 Qz1bc3 Qz11a8 Qz1caf Qz1cb0 Qz428 Qz2ef2 Qz1f40 Qz1e Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qz2fa7 Qz2ffb Qz1e3 Qzf Qz1197 Qz15 Qz118b Qz1189 Qz89e Qzaf Qz233f Qz1cc8 Qz2f92 Qz22cc Qzb Qz487 Qz2ffe Qz2fe4 Qz2f5e.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qz2f91 Qz2f93 Qz2f92 Qz2f90 Qz118b Qz1189 Qz89e Qz1d8 Qz1f43 Qz7cd Qzfc5 Qzd9f.
Import Qz2f96 Qz1197.
Import Qz2f8a Qz234b Qz2f97 Qz2f98 Qz2f69 Qz1cc8.
Import Qz2f8c Qz2f89 Qz2f5f Qz2fee Qz2fe7 Qz2f7b Qz2f09 Qz2f07 Qz2f14 Qz2f72 Qz2f1f Qz2f6e Qz2f64 Qz2f0d Qz2f1e Qz2f2d Qz2f71 Qz2f66.
(* The writer induction has a reached handler, but no continuing next
   iteration. Recover the pointer facts from this dispatch alone. *)
Lemma registered_creation_pointers input ctxt s0 k lower (a u:RunState) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer a ev ->guest_arenas a ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->gas_cell a ev 168=gas_cell a msg 152 ->
linked_slot a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
forall d e,reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
creation_pointer_context d e ev rec.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.

pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(indexed_transfer_tables_same_data a e bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(handler_indexed_fields input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(handler_sender_indexed input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) Journal G)as(Prefix & Sender).
assert(Le:gas_cell e ev 168=gas_cell e msg 152).
{ change(gas_cell(state_frame e)ev 168=gas_cell(state_frame e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(creation_handler d)e gc_body en ->
forall w,reached gc_body en gc_rest1 w ->creation_index_entry a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
destruct(index_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low (path_mapped _ _ _ _ Me AtG) (Warm Le) Rw)as(_ & Make).
exact(Make ca Arg Owned (Transport(warm_link_data a e msg Ea Init))). }
assert(Both:forall h,reached(creation_handler d)e gc_rest2 h ->tail_active h ->
forall w last v,reached gc_rest2 h sc_call w ->
evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")v),last) ->indexed_start w).
{ intros h V (child & r & Stack) w last ex Sc Fault.
destruct(handler_nonce_origin d e h (proj1 Me)V)as(en & AtG & Hit).
assert(Warm:forall b s,reached gc_body en gc_rest1 b ->evaluate(warm_call,b)=(None,s) ->deploy_index a s).
{ intros b s R RunW;exact(warmed_index a b s ev (path_mapped _ _ _ _ Me (reached_trans _ _ _ _ _ _ AtG R))
(Ready en AtG b R) RunW). }
destruct(nonce_path_contract input ctxt s0 k lower a u en h gc_rest2 D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low (path_mapped _ _ _ _ Me AtG) Hit (or_intror eq_refl) Warm)
as(actual & Contract).
pose proof Contract as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _).
pose proof(proj1(proj1 Stack))as Ev;unfold active_child in Active,Ev;rewrite Active in Ev;injection Ev as <-.
exact(contract_start input ctxt s0 k lower a u h w last actual r ex D U P Site
(reached_trans _ _ _ _ _ _ Handler V) Body Low Contract Stack Sc Fault).
}
assert(Commits:forall en branch t,reached(creation_handler d)e gc_body en ->
reached gc_body en branch t ->(branch=gc_col \/branch=gc_rest2) ->
indexed_sender t).
{ intros en branch t V R Arms.
refine(nonce_path_indexed input ctxt s0 k lower a u en t branch D U P Site
(reached_trans _ _ _ _ _ _ Handler V) Body Low (path_mapped _ _ _ _ Me V) R Arms _).
intros w s Hit RunW.
exact(warmed_index a w s ev (path_mapped _ _ _ _ Me (reached_trans _ _ _ _ _ _ V Hit))
(Ready en V w Hit) RunW). }
assert(Forget:forall en,named_indexed_sender a en ev bs tx msg fence first ->
named_sender en ev bs tx msg fence first).
{ intros en (p & rs & n0 & b & ar & lg & bu & sp & F & A & E & L & R & S & O & N & H & B0 & W & _).
exists p,rs,n0,b,ar,lg,bu,sp;repeat first [assumption | split]. }
assert(Reads:forall en w,reached(creation_handler d)e gc_body en ->reached gc_body en gc_rest1 w ->
creation_warm_row w ev /\creation_read_entry w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0 & Warm & Transport & ca & Arg & Owned).
destruct(reads_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low (path_mapped _ _ _ _ Me AtG) (Forget en (Warm Le)) Rw)as(Row & Make).
exact(conj Row(Make ca Arg Owned (Transport(warm_link_data a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(creation_handler d)e gc_body en ->reached gc_body en branch t ->
(branch=gc_col \/branch=gc_rest2) ->nonce_sender t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(nonce_path_sender input ctxt s0 k lower a u en t branch D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low Men AtB Arms _).
intros w s Rw RunW;exact(warmed_sender w s ev (path_mapped _ _ _ _ Men Rw)
(proj2(Reads en w AtG Rw))RunW). }
assert(Inputs:inputs92 d e ev rec).
{
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men (proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true (path_mapped _ _ _ _ Men Hit)
(Nonce en t gc_col AtG Hit (or_introl eq_refl))(indexed_sender_commits t true (path_mapped _ _ _ _ Men Hit) (Commits en _ _ AtG Hit (or_introl eq_refl)))). }
intros w Rw.
pose proof(reached_trans _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row & Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(creation_alive_seed w ev Mw Seed)|]].
exact(creation_deploy_seed input ctxt s0 k lower a u w ev D U P Site
(reached_trans _ _ _ _ _ _ RG Rw) Body Low Mw Seed).
- intros h AtH;split.
{ destruct(handler_nonce_origin d e h (proj1 Me)AtH)as(en & AtG & Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH)
(Nonce en h gc_rest2 AtG Hit (or_intror eq_refl))(indexed_sender_commits h false (path_mapped _ _ _ _ Me AtH) (Commits en _ _ AtG Hit (or_intror eq_refl)))). }
intros w last ex ActiveTail R Iw Fault.
exact(indexed_start_throw input ctxt s0 k lower a u w last e ev rec ex
D U P Site (reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ AtH R))
Body Low Fr Gap (Both h AtH ActiveTail w last ex R Fault) Iw Fault). }
split;[exact Inputs|split].
- intros h AtH w last ex Act Sc Fault;exact(Both h AtH Act w last ex Sc Fault).
- exact(creation_setup_pointer input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))).
Qed.
End Qz34b4.

Module Qz34b5.
Import Qz11a8.
Import Qz321a Qz3169.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2448 Qzd77 Qz12c Qzd Qz1b30 Qz17d9 Qz45e Qz200 Qz490 Qzfc5 Qz26 Qzd6c Qz2efa Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qz32a3 Qz32a8 Qz2ff0 Qz32ab Qz2fee Qz2fff Qz31cf Qz30e6 Qz1ba7 Qz1e3 Qzf Qz1d85 Qz15 Qza01 Qz2f5e Qz118b Qz1189 Qz89e Qzaf.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.

Import Qz34b4 Qzf1f Qzf11 Qzda6 Qz1a87 Qzf20 Qz18b3 Qz1928 Qz13e3 Qz136 Qz483 Qz1f43 Qz1cc8 Qz2f92 Qz22cc Qzb Qz487 Qza1.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

(* Split stack placement only at a successful start_child. All other
   paths, including a caught EvmErr, retain the executing parent. *)
Lemma registered_creation_entry input ctxt s0 k lower (a u e t:RunState) d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer a ev ->guest_arenas a ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
runtime_tables_owning a bs tx msg fence first owns ->caller_table_links a ->
child_access_rows a fl ev aa ak ->child_message_links a ev msg ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
creation_pointer_context d e ev rec /\
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) /\
(driver_stack_placed t \/
(exists w last,reached frame_dispatch_call a sc_call w /\evaluate(sc_call,w)=(None,last) /\state_frame t=state_frame last)).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target R Tables Rows Child Journal At Eq Run Flow.
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Tables bs tx Bs Ts)as(Fields & TxRows & _).
assert(Link:gas_cell a ev 168=gas_cell a msg 152).
{ rewrite !load_cell_word;exact(f_equal panSem.Word (proj1 Child)). }
assert(Init:linked_slot a msg 152).
{ intros h0 P0.
destruct(rebase_child_rows_to_runtime a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))
as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite A,(proj1 Child);apply load_cell_word|exact Ra]. }
pose proof(registered_creation_pointers input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields TxRows d e At Eq)as Ctx.
pose proof(proj2(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields TxRows d e At Eq))as Sender.
refine(conj Ctx(conj Sender _)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site At))as Me.
destruct(creation_op_parent input ctxt s0 k lower a u e t d ev rec r D U P Site At Body Low
Me Fr Gap Ctx Run Flow)as[(((St & _) & _) & _)|(_ & _ & h & z & w & last & Visit & _ & _ & _ & Sc & _ & Call & Exit)].
- left;destruct(executing_scratch_ptr t ev rec St)as(sp & _ & L & H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))).
- right;exists w,last;exact(conj(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Sc))(conj Call Exit)).
Qed.
End Qz34b5.

Module Qz34b6.
Import Qza14.
Import Qz27bf Qz200a.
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
Import Qz23b7 Qz23a7 Qz22cc Qz21d7 Qz23a3 Qz23b6 Qz23b4 Qz2456 Qz2448 Qz223d Qz23b5 Qz23a2 Qz23b3 Qz12c Qzd Qz788 Qz258 Qz13e3 Qz13c3 Qzda6 Qz18e Qz96 Qz2d0 Qz136 Qz13c4 Qze0d Qz36a Qzd9f Qz3c6 Qz118c Qz4f7 Qz1e Qz13b8 Qzddd Qz2d2 Qz4fb Qzf0c Qz2ef Qz1c59 Qz1d0 Qza0 Qza1 Qz196e Qz4ae Qzecf Qzf Qz1197 Qz352 Qz1c65 Qz982 Qz122d Qz1a0 Qzdfe Qzaf.
Import Qz2458 Qz2629 Qz257.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz197c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz468 Qz9cc Qzd Qz788 Qz309 Qz248 Qz469 Qz306 Qz463 Qz459 Qz46c Qz462 Qz1e Qz957 Qzb0 Qz464 Qz375 Qz1dd Qz1d0 Qzf Qzefe Qz1192 Qz15 Qz45c Qz9b.

Open Scope N_scope.

Import Qz30f.
Import Qz1237 Qz7cd Qz7ca Qzaf Qz1d00 Qzf0e Qzef0 Qzd9f Qz377 Qz2d0 Qz136 Qz96 Qza0 Qzda0 Qz257 Qz37c Qz1928 Qz2c4 Qz45f Qz1e3 Qz12c.
Import Qz1b3b Qz1b33 Qz1d01 Qz1cb9 Qz16d1 Qzee1 Qzda6 Qz769 Qz1e2.
Local Opaque evaluate guest_table guestAst.
Local Example child_start_cap:
excludes_site sp_unsafe neutral (function_body guestFn_frame_start)=true /\
check_live false (function_body guestFn_frame_start)=true /\directly_safe(function_body guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma paid_start_placed input ctxt s0 k lower head last child rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start (function_body guestFn_frame_start) head ->
mapped head -> startup_stack head child rec -> frame_record child -> w2n rec+104<=w2n child ->
scratchStart<=w2n rec ->gas_cell head child 112=panSem.Word msg ->readable_start_mode head child rec msg ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock last ->evaluate(function_body guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->
startup_stack last child rec.
Proof.
intros D start Init Root M (Ev & Cur & Em & Placed) Fr Gap Lo Ptr Mode U P Time Run.
destruct(paid_start_debit input ctxt s0 k lower head last child rec ret msg D Init Root Em Ev Cur Fr Gap Lo Ptr Mode U P Time Run)as(A & C & _ & Keep).
refine(conj A(conj C(conj (global_word_after _ head last _ _ Em Run) _))).
apply(placed_stack_from_fields head last child Placed).
+ intros a Field.
destruct(operand_stack_field_offset child rec a Fr Gap Field)as(Away & High).
refine(Keep a ltac:(lia) (or_intror High) _ Away).
destruct Field as(i & Off & Eq);left;right;exists i;split;[|exact Eq].
destruct Off as[<-|[<-|[<-|[]]]];auto.
+ destruct Placed as(base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Floor & Order & Hi).
destruct child_start_cap as(Ex & Live & CapSafe).
assert(CapInit:scratch_order (w2n child)(globals head))by(exists fp,top;auto).
destruct(cap_run _ head last _ _ (proj1 M) Ex Live CapSafe CapInit Run Logic.I)
as(f & sp & Fptr & Sp & Range).
pose proof Fptr as Fpost.
change(FLOOKUP(globals last)frame_ptr_key=Some(ValWord f))in Fptr.
rewrite(unchanged_frame_pointer (function_body guestFn_frame_start) head last _ (proj1 M) eq_refl Run)in Fptr.
unfold frame_ptr_key in Fptr;rewrite Fp in Fptr;injection Fptr as <-.
exists fp,sp;intuition lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma registered_paid_stack input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start begin_generic s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(begin_generic,s))) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site_mode false s t ev rec ->
readable_launch_rows s ->
driver_stack_placed t.
Proof.
intros D start Init Root U Pairs Time Ms Ga Fr0 Gap0 ((Ev & Old & Emp0 & _) & _) Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len) Rows.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(output_open_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:continuation_word en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(mapped_preserved _ _ _ _ Open Me)as Mo.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Placed & _).
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(resume_output_marks begin_generic s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(frame_open_saved_link en opened ev rec(n2w 1)msg _ (proj1 Me) Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(frame_open_disjoint_memory en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg _ Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->gas_cell entry msg i=gas_cell site msg i).
{ intros i I;apply HighCell;rewrite frame_slot_offset by lia;lia. }
assert(Final:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact(f_equal (@memory_globals _) Outer)|rewrite Last;exact Fin]. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite (Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i & I & ->);rewrite frame_slot_offset in H by lia;lia. }
pose proof(opening_keeps_registered en opened entry s msg (proj1 Me) Gen Gentry _ Open)as Registered.
assert(Q:readable_start_mode entry child cr msg).
{
- split.
+ apply NNPP;intro Miss.
refine(missing_readable_launch_rows s entry site msg hp _ _ (fun i I=>Fields i ltac:(lia)) Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold heap_ptr_at;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _ (or_intror(or_introl eq_refl))).
-- exact(Registered _ (or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check en opened _ (proj1 Me) Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(opened_child_handle_layout en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3) Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5) Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(fresh_log_fields_memory_frame opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite frame_slot_offset in Later by lia;lia. }
destruct(frame_open_operand_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
assert(At:reached Qz15.entry_call (set_clock k s0) (function_body guestFn_frame_start) entry)
by exact(reached_trans _ _ _ _ _ _ Root LocalStart).
assert(Ready:startup_stack entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(installed_frame_words input ctxt s0 k _ _ entry (strlit "evm_empty") D At (or_introl eq_refl)).
- apply(placed_stack_from_fields opened entry child Placed).
+ intros a (i & I & ->);apply Above.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+ destruct Placed as(base & height & cap & f & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & Bot & Fits & Max).
rewrite Gentry;exists f,top;auto. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ LocalStart))as CutTime.
rewrite Body in CutTime;cbn[snd]in CutTime.
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(startup_stack_data final t child cr Final
(paid_start_placed input ctxt s0 k lower entry final child cr out msg D Init At Men Ready Fr Gap Bottom Ptr Q U Pairs CutTime Body)).
Qed.
End Qz34b6.

Module Qz34b7.
Import Qzb.
Import Qza14.
Import Qz27bf Qz200a.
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
Import Qz23b7 Qz23a7 Qz22cc Qz21d7 Qz23a3 Qz23b6 Qz23b4 Qz2456 Qz2448 Qz223d Qz23b5 Qz23a2 Qz23b3 Qz12c Qzd Qz788 Qz258 Qz13e3 Qz13c3 Qzda6 Qz18e Qz96 Qz2d0 Qz136 Qz13c4 Qze0d Qz36a Qzd9f Qz3c6 Qz118c Qz4f7 Qz1e Qz13b8 Qzddd Qz2d2 Qz4fb Qzf0c Qz2ef Qz1c59 Qz1d0 Qza0 Qza1 Qz196e Qz4ae Qzecf Qzf Qz1197 Qz352 Qz1c65 Qz982 Qz122d Qz1a0 Qzdfe Qzaf.
Import Qz2458 Qz2629 Qz257.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz197c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz468 Qz9cc Qzd Qz788 Qz309 Qz248 Qz469 Qz306 Qz463 Qz459 Qz46c Qz462 Qz1e Qz957 Qzb0 Qz464 Qz375 Qz1dd Qz1d0 Qzf Qzefe Qz1192 Qz15 Qz45c Qz9b.

Open Scope N_scope.

Import Qz30f.
Import Qz1237 Qz7cd Qz7ca Qzaf Qz1d00 Qzf0e Qzef0 Qzd9f Qz377 Qz2d0 Qz136 Qz96 Qza0 Qzda0 Qz257 Qz37c Qz1928 Qz2c4 Qz45f Qz1e3 Qz12c.
Import Qz1b3b Qz1b33 Qz1d01 Qz1cb9 Qz16d1 Qzee1 Qzda6 Qz769 Qz1e2.
Local Opaque evaluate guest_table guestAst.
Local Example child_start_cap:
excludes_site sp_unsafe neutral (function_body guestFn_frame_start)=true /\
check_live false (function_body guestFn_frame_start)=true /\directly_safe(function_body guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qzda6 Qz1b33 Qzf0c Qzf02 Qz18e Qzf0e Qz34b6.
Lemma creation_stack_at_start {F}(op opened entry:state 64 F) ev rec m child cr:
mapped op ->guest_arenas op ->empty_word op ->
active_child op ev ->FLOOKUP(globals op)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->has_word op(strlit "msg")m ->has_word op(strlit "kind")(n2w 2) ->
evaluate(function_body guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->active_child entry child ->
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) ->
frame_record child ->empty_word entry ->startup_stack entry child cr.
Proof.
intros M Arena Em Ev Prev Top Room Msg Kind Run G Act Cur Other Fr Empty.
pose proof Arena as(hp & fp & top & (_ & Fe & Se) & _ & _ & _ & Low & _).
change(FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord top))in Se.
rewrite Top in Se;injection Se as <-.
pose proof(returned_frame_open_length op opened ev m fp m _ _ M Ev Msg Fe Top Low (or_intror(N.le_refl _)) Room (load_cell_word op m 120) Run)as CodeRoom.
pose proof(open_preserves_arenas op opened _ M Arena Run Logic.I)as Post.
destruct(opened_placed_stack op opened ev(n2w 2)m fp m _ _ M Em Ev (ex_intro _ rec Prev) Kind Msg Fe Top Low
(or_intror(N.le_refl _))Room(load_cell_word op m 120)CodeRoom Run Post)
as(cc & cr0 & [= <-] & _ & Cur0 & Bottom & Gap & Placed & _).
pose proof Cur as C;rewrite G,Cur0 in C;injection C as <-.
refine(conj Act(conj Cur(conj Empty _))).
apply(placed_stack_from_fields opened entry child Placed).
- intros a Field;apply Other.
destruct(operand_stack_field_offset child cr0 a Fr Gap Field)as(_ & Bound).
intros(i & L & Eq);subst a.
pose proof(w2n_lt child);rewrite frame_slot_offset in Bound by lia;lia.
- destruct Placed as(base & height & cap & f & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & Bot & Fits & Max).
rewrite G;exists f,top;auto.
Qed.
End Qz34b7.

Module Qz34b8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qz13fd.
Import Qzd80 Qze0e Qzc42 Qz1518 Qz13fc Qzd77 Qz14ff Qz257 Qz192a Qz190f Qz14fd Qz200 Qz9af Qz171a Qz1bc4 Qz1210 Qz1e Qz2ef Qz1928 Qz1d0 Qz1a8a Qz18bb Qz1723 Qz192c Qz176f Qzdff Qzd81 Qzf Qz819 Qz15 Qza01 Qz84f Qzc81 Qz1a0 Qz1c71 Qz18b3.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

(* Frame the shared block key workspace, including the branch of
   get_code that only fills the workspace before marking tx+40. *)
Theorem registered_key_area {F}(s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first (owns:word 64->N->Prop) packet bytes:
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
let Live:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u in
Live s ->Live t.
Proof.
intros M Gl Dom Byte W Sub End (_ & _ & _ & TxEnd & Low) Live (Reg & Links).
assert(Keys:forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by(intros;now rewrite Gl).
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(block_key_address bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
change(w2n hp<=scratchStart)in Max.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
split.
2:{ refine(payment_links_window s t bs tx msg fence first hp hp owns (block_key_address bs) 64 (w2n bs)
G H Stop (N.le_refl _) ltac:(right;split;lia) (or_introl Own) _ _ Dom Byte (N.le_refl _) (or_intror Prefix) _ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold segment_apart in Far.
destruct Ready as(Base & _ & Str & Ready0).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(runtime_group_snapshot s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al (conj(N.le_refl _)Max) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte (RowWords _ Group)).
- refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
unfold contained_word in C;apply W;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
unfold contained_word in C;apply W;lia.
Qed.
End Qz34b8.

Module Qz34b9.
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
Import Qzd80 Qz1a9e Qz1a6d Qz84d Qz18c3 Qzf8c Qz84b Qz12c Qzd Qzb Qz170b Qze35 Qz1e Qzf0f Qzf8e Qzf12 Qz1605 Qz1a69 Qzdff Qzd81 Qzf20 Qzf Qz819 Qza12 Qzf8b Qz848 Qzf95 Qz1a0 Qza0c Qzd7b Qz89e Qze32.
Open Scope N_scope.

Local Abbreviation setter := (function_body guestFn_htab_set).

Local Opaque evaluate guest_table guestAst.


Import Qz1f32 Qz13fc Qz13fa Qz257 Qz1210 Qz2b8d Qz3331 Qz3302 Qz316d Qz18bb Qz1723 Qz18b3.

(* Warming replaces a single message row, possibly relocating its arrays.
   Neither the block and transaction rows nor the selected directory
   pieces belong to the row being updated. *)
Theorem registered_warm_query {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop) r hp key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
caller_table_links s ->covered_reads dir (w2n arr+128) (w2n tx) owns s ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->warm_query r hp key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links t /\covered_reads dir (w2n arr+128) (w2n tx) owns t.
Proof.
intros BsOwn TxOwn FenceOwn M (Group & Catalog) Links Covered Slot Row H Q ArgD Key Val Run.
destruct(warm_query_owned s t bs tx msg fence first r hp key value ret owns BsOwn TxOwn FenceOwn
M Group Slot Row H Q ArgD Key Val Run)as(Post & W & _ & top & Pt & Grow).
pose proof Group as(h0 & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first h0 old fresh warm owns)in L.
pose proof L as(Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
pose proof(heap_fold s hp h0 H Ptr)as E;subst h0.
destruct(warm_binding_spec s msg r Slot)as(spec & Member & AtSlot).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(reusable_address_unique s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a [B|[T|[Msg|(q & b & len & Iq & Seg & Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold contained_word in *;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(reusable_set_segment s t hp r key value ret (proj1 Row) H Max M ArgD Key Val Run b len a
Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) Cell). }
pose proof(block_set_names s t ret M Run)as Names.
assert(Account:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts")).
{ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (setter,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
pose proof(Names (builder_index_name false)ltac:(cbn;tauto))as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Covered as(h & parts & records & zones & ix & P & Frozen & Areas).
pose proof(heap_fold s hp h H P)as Eq;subst h.
split;[split;[exact Post|]|split].
- refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm (w2n tx) parts records zones ix
M Catalog L Cold Pt Grow Account Name Dom Byte Frozen _).
intros b len Pick a C;exact(W b len a (proj1(Areas b len Pick)) C).
- exact(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns L Cold Pt Grow
(eq_trans(Names _ (or_introl eq_refl))Bs)(eq_trans(Names _ (or_intror(or_introl eq_refl)))Ts) Dom Byte Links).
- refine(covered_step dir (w2n arr+128) (w2n tx) owns s t hp top parts records zones ix
Covered Frozen M H Pt Grow Dom Byte Account Name _).
intros b len Pick a C;exact(W b len a (proj1(Areas b len Pick)) C).
Qed.
End Qz34b9.

Module Qz34ba.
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
Import Qz1c4 Qzd80 Qz2c1 Qz1d87 Qz1d8d Qz21de Qz1f32 Qzd77 Qz12c Qzd Qz1c13 Qzb Qzf24 Qzda6 Qz96 Qz136 Qzd9f Qz1e Qz13b8 Qz1abe Qz36b Qza0 Qz769 Qz18d2 Qz822 Qz1a87 Qzf20 Qzf Qz819 Qza12 Qz190 Qz12b Qz1a0 Qze32 Qz9b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Import Qz34b9 Qz18bb Qz3302 Qz18c0 Qz18b7 Qz18b3.
Section Warm.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let Active:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.

Lemma warm_frame s t:state_frame t=state_frame s ->Active s ->Active t.
Proof.
intros Same (Reg & Links & Read).
exact(conj(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg)
(conj(caller_table_links_frame s t Same Links)(covered_same _ _ _ _ s t Same Read))).
Qed.

Lemma registered_address(s t:state 64 F) ev r hp addr ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Active s ->Active t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
apply(warm_frame fin t (eq_trans EndFrame Inner)).
pose proof(warm_frame s en eq_refl Init)as(Reg & Links & Read0).
exact(registered_warm_query en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
r hp addr (n2w 1) rv BsR TxR MsgR Men Reg Links Read0 (or_introl S152)
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) Hp (or_introl(or_intror(conj High Fit)))
eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma registered_after(s t:state 64 F) ev r hp addr c ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Active s ->Active t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(warm_frame u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(warm_frame fin u Inner).
exact(registered_address en fin ev r hp addr rv Fr M Ev S168 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR (warm_frame s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact Init.
Qed.

Lemma registered_warm_local(s t o:state 64 F)root stack ev rec tail l (builder:Qzd77.builder_region) a b c ck:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros M Original Name C0 E BsR TxR MsgR Init.
pose proof Original as(N & Ix & LF & LH);pose proof Name as Addr;pose proof C0 as C.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(warm_frame z t Ft).
exact(registered_after en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
BsR TxR MsgR (warm_frame s en eq_refl Init)).
Qed.
End Warm.
End Qz34ba.

Module Qz34bb.
Import Qz18c3.
Import Qz257 Qzf8b Qz338d Qz13fa.
Import Qz13fc.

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
Import Qzd80 Qze0e Qz24a0 Qz1a70 Qz1dae Qz1db4 Qz1daf Qz1db0 Qz1f32 Qz1724 Qzf11 Qzf1f Qz12c Qzd Qz170a Qzf2b Qz1b8 Qz170d Qz1727 Qz170f Qz136 Qz1f45 Qz169f Qz483 Qz1033 Qzf32 Qz1f41 Qz1f44 Qz2e93 Qzf33 Qz1e Qze13 Qze02 Qzd5 Qz959 Qzb0 Qz17dd Qz1ac2 Qz2ef Qz8a Qz95a Qz30f Qz1d0 Qza0 Qz2eb8 Qz769 Qz18d2 Qzd81 Qz1a68 Qzf20 Qzf Qz819 Qza12 Qz1029 Qz13fe Qza01 Qz84f Qz1726 Qz848 Qz1a0 Qzc7 Qz9b.
Import Qz1701.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Import Qz34b8 Qz34b9 Qz34ba Qz3342 Qz3302 Qz18bb Qz18b3 Qz190f Qzd77 Qz18b7.
Lemma registered_warm_storage {F}(c t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws dir floor packet bytes (owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
216<=w2n bs ->mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
(forall x len,message_table_regions bs pl rows n bo arr tx log builder fence first x len ->owns x len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,sel p len ->owns p len) ->
let Active:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) sel s in
Active c ->Active t.
Proof.
intros builder Floor M Fr Ev Sk Car Links Order Rx Run Sub Early Journal Incl Active (Rc & Lc & Reads).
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
assert(Ie:Active e).
{ destruct(registered_key_area c e bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M G1 D1 B1 (fun ptr W=>U1 ptr W) Sub Early Journal (conj Rc Lc))as(R & L).
refine(conj R(conj L(covered_band dir tx (w2n arr+128) sel c e M Reads _ D1 B1 _ _ _))).
- intros h H;exists h;split;[exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))G1)H)|lia].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))G1).
- exact(f_equal(fun g=>FLOOKUP g(builder_index_name false))G1).
- intros p len O Lo Hi x (Lx & _);apply U1;right;lia. }
destruct Ie as(Re0 & Le & Read).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(registered_warm_query e u2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns b hp _ _ v2
BsO TxO FenceO Me Re0 Le (covered_incl e dir _ _ sel owns Incl Read) (or_intror Field) Tb2 Hp Q T K V Run2)as(Ru & Lu & Cu).
destruct(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u2 _ Final (conj Ru(conj Lu Cu)))as(Rf & Lf & _).
refine(conj Rf(conj Lf (covered_same _ _ _ _ u2 _ Final _))).
destruct(warm_query_owned e u2 bs tx msg fence first b hp _ _ v2 owns BsO TxO FenceO Me (proj1 Re0)
(or_intror Field) Tb2 Hp Q T K V Run2)as(_ & Words & _ & top & Pt & Grow).
pose proof(block_set_names e u2 v2 Me Run2)as Names.
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel e u2 Me Read _ Dom Byte _ (Names (builder_index_name false) ltac:(cbn;tauto)) _).
- intros h H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;exists top;auto.
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_htab_set,e)(proj1 Me) _ _ _ Run2);vm_compute;reflexivity.
- intros p len O _ _ x Cell;exact(Words p len x (Incl p len O) Cell).
Qed.
End Qz34bb.

Module Qz34bc.
Import Qzd80 Qz18b7 Qzd77 Qz96 Qza0 Qz1a8a Qz12c Qz2da0 Qz3212 Qz2ea6 Qz321c.
Import Qz1701.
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
Import Qze0e Qz2e9 Qz505 Qz2c1 Qz1d89 Qz1f2b Qz1db1 Qz1cdb Qz1f29 Qz1038 Qzd77 Qzd Qzb Qz16f2 Qz1b8 Qz1709 Qz170b Qz1727 Qz1a9c Qz1700 Qz169f Qzd6c Qz1e Qze13 Qzd5 Qzb0 Qz2ef Qz165e Qz1257 Qz1dd Qz30f Qz1e9d Qz1d0 Qzf2c Qz321b Qz3169 Qz1e3 Qzd81 Qzf Qz1029 Qz15 Qza01 Qz84f Qz1726 Qz1a0 Qzc7 Qz12ce Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.


Import list.
Import alist.




Import Qz3326 Qz3328 Qz190f Qz18bb Qz18c0 Qz18b3 Qz81c Qze0e Qz80b Qz848 Qz89e Qzd7d Qz819.
Import alignment.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Lemma transient_frame (s t:state 64 F):state_frame t=state_frame s ->G s ->G t.
Proof.
intros Same (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same R)|exact(caller_table_links_frame s t Same W)].
Qed.

Lemma transient_query (s:state 64 F):G s ->owned_query 52 owns (block_key_address bs).
Proof.
intros(R & _).
set(key:=block_key_address bs).
assert(Own:owns key 64)by(apply Cover;left;left;apply Qze0e.active_key_region).
pose proof(proj1 R)as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B).
destruct(B key 64 Own)as(_ & _ & Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
split;[exact Fit|].
assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j & J & ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address key 52 j Fit J).
pose proof(N.div_mod (w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod (w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n key+j)8 ltac:(discriminate));lia.
Qed.

Theorem registered_transient_tail (start u t:state 64 F) f rest ret:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
mapped start ->reached Qz15.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
has_word u(strlit "k")(block_key_address bs) ->creation_journal_names u log ->G u ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site M At Kind Key Names Gu Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz1d0.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.

pose proof(proj1(proj1 Gu))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
destruct(transient_frame u en eq_refl Gu)as(Reg & Links).
apply(transient_frame z (empty_locals(set_locals(locals u)z)) eq_refl).
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qz1257.call_child _ _ _ _ _ _ _ Here En))as Visit.
set(spec:=Build_record_table 64 52 56 8).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
assert(Mut:~List.In(record_offset spec)[8;24;40;56])by(vm_compute;intuition discriminate).
destruct Kind as[->| ->].
- pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
destruct(payment_mutable_jset en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab (block_key_address bs) val v
(path_mapped _ _ _ _ M Visit) Cover Names Bounds Member (N.le_refl _) Slot Mut (transient_query u Gu)
T K V Reg Body Links)as(R & W & _);exact(conj R W).
- pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
destruct(payment_mutable_jdel en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab (block_key_address bs) v
(path_mapped _ _ _ _ M Visit) Cover Names Bounds Room Member Mut Slot T K Reg Body Links)as(R & W & _);exact(conj R W).
Qed.
End Driver.
End Qz34bc.

Module Qz34bd.
Import Qzd80 Qz18b7 Qzd77 Qz96 Qza0 Qz1a8a Qz12c Qz2da0 Qz1a8b Qzdfe Qz34bc.
Import Qz1701.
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
Import Qze0e Qz2e9 Qz505 Qz2c1 Qz1d89 Qz1f2b Qz1db1 Qz1cdb Qz1f29 Qz1038 Qzd77 Qzd Qzb Qz16f2 Qz1b8 Qz1709 Qz170b Qz1727 Qz1a9c Qz1700 Qz169f Qzd6c Qz1e Qze13 Qzd5 Qzb0 Qz2ef Qz165e Qz1257 Qz1dd Qz30f Qz1e9d Qz1d0 Qzf2c Qz321b Qz3169 Qz1e3 Qzd81 Qzf Qz1029 Qz15 Qza01 Qz84f Qz1726 Qz1a0 Qzc7 Qz12ce Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.


Import list.
Import alist.




Import Qz3326 Qz3328 Qz190f Qz18bb Qz18c0 Qz18b3 Qz81c Qze0e Qz80b Qz848 Qz89e Qzd7d Qz819.
Import alignment.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.


Theorem registered_transient (start e t:state 64 F) ret:
mapped start ->reached Qz15.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
sok(params(strlit "set_transient_storage"))e ->creation_journal_names e log ->G e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M0 At (Early & After) KeyGap Sk So Names0 Init Run.
pose proof(proj1(proj1 Init))as R.
pose proof Bounds as(_ & JB & BA & AT & _).
pose proof(path_mapped _ _ _ _ M0 At)as M.

pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz169f.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
pose proof(returning_storage_key_is_buffer (set_locals ls1(dec_clock e)) z1 (block_key_address bs) v1 C Sk ltac:(pose proof(w2n_lt tx);lia) Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }

assert(Own:owns (block_key_address bs) 64)by(apply Cover;left;left;apply Qze0e.active_key_region).
assert(Gx:globals x2=globals e)by exact(eq_trans G2 G1).
assert(N2:creation_journal_names x2 log)by(unfold creation_journal_names;rewrite Gx;exact Names0).
assert(ScratchRoom:w2n(block_key_address bs)+52<=w2n arr+128)by lia.
assert(R2:G x2).
{ split.
- exact(registered_key_scratch_frame e x2 bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
(block_key_address bs) 52 M (proj1 Init) (or_intror(conj eq_refl(conj eq_refl ScratchRoom))) Early ltac:(lia) Own
Gx (eq_trans Dom2 D1) (eq_trans B2 B1) W).
- refine(payment_links_window e x2 bs tx msg fence first h h owns (block_key_address bs) 64 0 R Hp
ltac:(unfold heap_ptr_at;rewrite Gx;exact Hp) (N.le_refl _) (or_intror(conj Early After)) (or_introl Own)
_ _ (eq_trans Dom2 D1) (eq_trans B2 B1) (N.le_0_l _) (or_introl eq_refl) _ (proj2 Init)).
+ now rewrite Gx.
+ now rewrite Gx.
+ intros a _ _ Away;apply W;lia. }
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-G ?last=>apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t2 last eq_refl)end.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(registered_transient_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x2 t2 (strlit "jdel") [] ret
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) K2 N2 R2 Ey).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & AllocRoom & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(AllocRoom Hi);change(w2n(n2w 32:word 64))with 32 in AllocRoom.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(store_eval_frame _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(heap_next h(n2w 32)));lia. }
set(top:=heap_next h(n2w 32))in *.
assert(G5all:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord top))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(Step:table_heap_frame x2 x5 h top).
{ constructor.
- unfold heap_ptr_at;rewrite Gx;exact Hp.
- unfold heap_ptr_at;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold top,heap_next;apply aligned_align.
- lia.
- apply RestG;discriminate.
- apply RestG;discriminate.
- exact(eq_trans D5 D4').
- exact(eq_trans B5 B4).
- exact Keep. }
assert(R5:G x5).
{ split.
- refine(registered_table_heap_frame x2 x5 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes h top
(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ L2)) (proj1 R2) (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Step _ _);
apply RestG;discriminate.
- exact(payment_runtime_frame x2 x5 bs tx msg fence first owns h top (proj1(proj1 R2)) Step (proj2 R2)). }
assert(N5:creation_journal_names x5 log).
{ unfold creation_journal_names;rewrite !RestG by discriminate;exact N2. }
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
lazymatch goal with |-_ /\caller_table_links ?last=>apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t4 last eq_refl)end.
exact(registered_transient_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) K5 N5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Driver.
End Qz34bd.

Module Qz34be.
Import Qzd77.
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
Import Qzd80 Qze0e Qz24a0 Qz1a70 Qz1dae Qz1db4 Qz1daf Qz1db0 Qz1f32 Qz1724 Qzf11 Qzf1f Qz12c Qzd Qz170a Qzf2b Qz1b8 Qz170d Qz1727 Qz170f Qz136 Qz1f45 Qz169f Qz483 Qz1033 Qzf32 Qz1f41 Qz1f44 Qz2e93 Qzf33 Qz1e Qze13 Qze02 Qzd5 Qz959 Qzb0 Qz17dd Qz1ac2 Qz2ef Qz8a Qz95a Qz30f Qz1d0 Qza0 Qz2eb8 Qz769 Qz18d2 Qzd81 Qz1a68 Qzf20 Qzf Qz819 Qza12 Qz1029 Qz13fe Qza01 Qz84f Qz1726 Qz848 Qz1a0 Qzc7 Qz9b.
Import Qz1701.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Import Qz34b8 Qz34bb Qz3302 Qz3342 Qz13fc.
Import Qz34bc Qz34bd Qz18bb Qz18b3 Qz190f Qzd7d Qz2ea6 Qz1a8a Qz192d Qz265b Qz171b Qz1716 Qzd81 Qza0.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.


Variable sel:word 64->N->Prop.
Hypothesis Incl:forall b len,sel b len ->owns b len.
Let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=F).

Theorem registered_load_writer (h x z:state 64 F) ev rec kb a b site f args body ls rt r:
let builder:=BuilderKeyBuffer buf in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
load_writers f=true ->lreach(function_body guestFn_op_sload)h site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
f<>strlit "get_storage" ->qbb h ev rec x ->G x ->Read x ->G z /\Read z.
Proof.
intros builder M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Early OtherFn Bank Rx ReadX.
pose proof Bounds as(Before & JB & BA & AT & AF).
assert(Sub:forall p len,message_table_regions bs pl rows n bo arr tx log builder fence first p len ->owns p len)
by(intros p len O;apply Cover;now left).
assert(RM:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first)
by(exact(runtime_subset x bs tx msg fence first _ owns (proj1(proj1 Rx)) Sub)).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Above:globals z=globals x ->
(forall p,w2n arr+128<=w2n p ->memory z p=memory x p) ->Read z).
{ intros Gl Words;refine(covered_band dir tx (w2n arr+128) sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold heap_ptr_at;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y (Ly & _);apply Words;lia. }
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof Order as(Lo & Hi).
pose proof(All _ _ (lreach_reached _ _ _ _ At))as Sx.
unfold load_writers in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia) At Here En Body Flow)as(Gl & W).
split;[|apply Above;[exact Gl|intros p LoP;apply W;right;lia]].
rename W into Words;rename KB into Kgap.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0 & os & fs & warm0 & H & Al & Max & BL & TL & MF0 & Fst & Limit & _).
split.
* refine(registered_heap_above x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (w2n bs)
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (proj1 Rx) Prefix (N.le_refl _) ltac:(lia) ltac:(lia) _ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
* assert(show_fence:w2n fence<=w2n hp0)by lia. refine(payment_links_window x z bs tx msg fence first hp0 hp0 owns hp0 0 (w2n bs)
(proj1(proj1 Rx)) H _ (N.le_refl _) (or_introl (show_fence)) (or_intror eq_refl) _ _ D B (N.le_refl _) (or_intror Prefix) _ (proj2 Rx)).
-- unfold heap_ptr_at;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
- apply bool_decide_spec in Other.
assert(Quiet:evm_quiet_fn f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Other as[->|[->| ->]].
+ pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C Sx
ltac:(pose proof(w2n_lt tx);lia) Body)as(Gl & _ & _ & _ & W & _).
split;[exact(registered_key_area x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mx Gl D B W Sub Early Bounds Rx)|].
apply Above;[exact Gl|intros p Low;apply W;right;lia].
+ pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB (All _ _ (reached_root _ _)) Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x c eq_refl Rx)as Rc.
destruct(registered_warm_storage c z bs pl rows n bo arr tx log buf msg fence first ev fl a' b' v ws dir floor packet bytes owns sel
ltac:(lia) Mx Fr (proj1(proj1(proj1(proj1 Bank)))) Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order (rt_same x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl) Body Sub Early Bounds Incl
(conj(proj1 Rc)(conj(proj2 Rc)(covered_same _ _ _ _ x c eq_refl ReadX))))as(R & LinksZ & ReadZ).
exact(conj(conj R LinksZ)ReadZ).
+ contradiction.
Qed.
End Driver.
End Qz34be.

Module Qz34bf.
Import Qz13fa.
Import Qzd77 Qz31d3 Qz321f Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz1cd1 Qz21c4 Qz234a Qz192f Qz12c Qz257 Qzfaa Qz96 Qz136 Qz1bd3 Qzd6c Qz483 Qz1e Qz1c25 Qz1ac2 Qz30f Qz1d0 Qz3296 Qz31d6 Qzf Qze74 Qz15 Qz1a0 Qz1e2 Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz13fd Qz2ea6 Qz322b Qz34be Qz34bc Qz3342 Qz3302 Qzd77 Qz18bb Qz18b3 Qz190f Qzd7d Qz1a0 Qz9b Qza0 Qz819.

Import Qz34b8 Qz192d Qz1a8a Qz1d8a.
Import Qz3298 Qz13fc.
Section Quiet.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun u:S=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\caller_table_links u.
Let Read:=covered_reads dir (w2n arr+128)(w2n tx)sel (F:=HostMemory.HostMemory).
Definition quiet_registration (x:S):=G x /\Read x.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma quiet_older (x y:S):mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->
quiet_registration x ->quiet_registration y.
Proof.
intros Mx D B Keys W (Rx & C).
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(payment_below_heap bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys (fun a Bound=>W a (N.le_trans _ _ _ Bound Max)) Rx)|].
refine(covered_band dir tx (w2n arr+128) sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q (_ & Eq);apply W;lia.
Qed.


Lemma quiet_operand_keep x y:mapped x ->operand_heap x y ->quiet_registration x ->quiet_registration y.
Proof.
intros M (Gl & D & B & W);exact(quiet_older x y M D B ltac:(intros;now rewrite Gl) W).
Qed.

Context (cacheTag:storage_pin).
Lemma registered_quiet_expand (start x t h:S) ev rec ws kb X site args p ls rt r:
panSem.code start=guest_table ->reached Qz15.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->
Qz1d0.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t /\(quiet_registration x ->quiet_registration t).
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After ((((R & Sx & Bank & Cell) & Layout & High) & Bf & Ba) & Rx).
split.
- exact(bundle_setup_expand cacheTag start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r Cs Root Here M Fe Gap Enter Body Fl Before After (conj(conj(conj(conj R(conj Sx(conj Bank Cell)))(conj Layout High))(conj Bf Ba))Rx)).
-
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz15.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(quiet_older x t M Dom Be _ Low).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
+ exact(K key A).
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
Qed.
End Quiet.
End Qz34bf.

Module Qz34c0.
Import Qz1a8e Qz1a8f Qz1a7c.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz145a Qz15d5.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15dc Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d Qz15dd Qz1565 Qz1569 Qz1509 Qz1564.
Import Qz15e4 Qz18c3 Qz18ff.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz18e2 Qz176e.
Import Qz1a7b Qz1939 Qze32 Qz1659.
Theorem registered_transaction_query_set (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->query_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,heap_ptr_at t hp /\table_address row=dst /\truncate_row t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(query_tx_tables s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(query_tx_key_at s dst key hp item Supported H ltac:(congruence) RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(read_directory_insert s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & Origin & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(table_address item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(mutable_field_apart s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold gas_cell in Same|-*;rewrite (proj2 Tframe) in Same.
+ change(memory s(tx+n2w i)%w=Word(table_address item))in Same;congruence.
+ unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:catalog_protected_region parts records zones packet(w2n stop-w2n packet) ->
catalog_protected_region more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.
End Qz34c0.

Module Qz34c1.
Import Qz18d2.
Import Qz22cc Qz2448 Qz1a70 Qz1c13.
Import Qz18b7 Qz34c0 Qz190a Qz2539 Qz1a8f Qz1eda Qz1a8a Qz1a91 Qz18b3.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Theorem readable_account_jset {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped entry ->reached commit entry jset s ->has_word entry(strlit "addr")key ->(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->
(forall b len,base b len ->owns b len) ->reg s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
caller_table_links s ->reg t /\caller_table_links t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof Ptr as H.
destruct(commit_jset_operands entry s tx (proj1 M) At Ts)as(tab & arg & val & _ & Slot & Tab & Key & Value).
pose proof(modify_state_commit_journal_key entry s key (proj1 M) Addr At)as K0.
change(has_word s(strlit "key")key)in K0;unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->gas_cell en tx i=gas_cell s tx i).
{ intros i Bound;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Field:gas_cell en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 (proj1 R) H Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Entries:preserves_reservations s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/owns b len).
refine(runtime_table_restriction en bs tx msg fence first both extra (fun b len I=>or_introl I) _).
exact(reserved_tables_across_journal s en bs tx msg fence first h top both log
(combine_runtime_regions s bs tx msg fence first extra owns Rt (proj1 R)) H Top Al Span Before After (or_intror Jown)
(Nm _ (or_introl eq_refl))(Nm _ (or_intror(or_introl eq_refl))) Dom Byte Write). }
assert(Qen:(separated_block_account_key bs key \/created_key en bs tx msg fence first key)).
{ destruct Q as[Sep|New];[now left|right;exact(created_key_keep s en _ _ _ _ _ _ Entries New)]. }
assert(Query:query_tx_key en tab key).
{ pose proof(proj1 Ren)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Te & _).
destruct(proj1(proj2(L bs tx Bs Te)) modified_account_spec Member)as(hr & r & Pr & Sr & Tr).
change(gas_cell en tx 16=Word(table_address r))in Sr.
assert(A:table_address r=tab)by congruence.
exists hr,r;exact(conj Pr(conj A(conj Tr(account_query en bs tx msg fence first owns tab hr r key
(proj1 Ren)(proj1(L bs tx Bs Te))Qen Field Pr A Tr)))). }
destruct(registered_transaction_query_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop modified_account_spec tab key val v owns
Base Me Ren Member ltac:(cbn;tauto || intuition discriminate) Query Field T K V Exec)as((hi & row & Hp & Address & New) & Rfin & Cells).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
apply(caller_table_links_frame fin t End).
exact(payment_runtime_set_by en fin bs tx msg fence first owns false modified_account_spec tab key val v (proj1 Ren)
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq) Member Field Me T K V (or_introl Query) Exec).
Qed.
End Qz34c1.

Module Qz34c2.
Import Qz34c1 Qz332a Qz253b Qz1eda Qz15 Qz1e3.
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
Import panLang.
Import Qzd80 Qz18b7 Qzd77 Qzd Qz1908 Qz1909 Qzb Qz190f Qzd7d Qz1e Qz2ef Qz81c Qz1d0 Qza14 Qz1a8b Qz3326 Qz18bb Qz18c0 Qz2cb2 Qz1e8d Qz1a0 Qzdfe Qz89e Qz190b Qz18b3.
Import Qz819 Qza0.
Import Qz1e8c Qz1ec1 Qzf20 Qz18d2 Qz9b.
Open Scope N_scope.

Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem destruct_account_commit input ctxt s0 k en t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0) commit en ->
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->(owned_query 20 owns key \/separated_block_account_key bs key) ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D Root base reg Map Key Q Base Room (J & Cap) Geo Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s=>reg s /\caller_table_links s).
refine(observed_commit_return en t P ret Map Run _ _ _ (conj Init Links)).
- intros s z E (R & W);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame s z E W).
- intros s z Ms Data Dom Byte (R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }

split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W).
- intros b u v value Kind At Eval (R & W).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(commit_jset_operands en u tx Code At Ts)as(tab & arg & val & _ & Slot & Tab & Key0 & Value).
pose proof(modify_state_commit_journal_key en u key Code Key At)as Ku.
change(has_word u(strlit "key")key)in Ku.
pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code At)as Bind.
assert(Names:creation_journal_names u log).
{ split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct Q as[Q|Sep].
2:{ destruct Geo as(Lo & Hi & Arr & Tx & Floor).
exact(readable_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map At Key (or_introl Sep) Base R Lo ltac:(lia) ltac:(lia) ltac:(lia) (proj1 Names)(proj2 Names) Eval W). }
destruct(payment_mutable_jset u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns commit_account_spec tab key val value
(path_mapped _ _ _ _ Map At) Base Names Geo ltac:(unfold tx_rows,commit_account_spec;cbn[List.In];tauto)
ltac:(unfold commit_account_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt & L & Cells).
exact(conj Rt L).
+ pose proof(transfer_table_bindings_at_reached en u commit clear_storage (or_introl eq_refl) Code At)as Bind.
assert(Names:creation_journal_names u log).
{ split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
pose proof(proj1 R)as(h & _ & _ & _ & _ & _ & _ & Gap & _ & _ & _ & _ & Bs & Ts & _).
destruct(clear_storage_key input ctxt s0 k u clear_storage u bs tx log D
(reached_trans _ _ _ _ _ _ Root At)(reached_root _ _) Bs Ts (proj1 Names) Gap)as(Buf & End).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
exact(proj1(history_clear_word u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value
(path_mapped _ _ _ _ Map At) Base Room Names Geo Buf ltac:(lia)
heap_limit (or_intror(N.le_refl _)) R Eval ltac:(lia) W)).
Qed.
End Qz34c2.

Module Qz34c3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18ea Qz9cc Qz18eb Qz18d7 Qz785 Qz489 Qz505 Qza2 Qza1 Qza0 Qz1e3 Qz1d0 Qz30f Qza14 Qz487 Qz483 Qz78f Qz1e Qz15 Qz1dd Qz2ef Qzdfe Qz1a0 Qz18bb Qzf20 Qz13fc Qzb Qzf Qzd Qzb0 Qz9b Qz18fd Qz18fb Qz969 Qz18e1 Qz95a Qz1e2 Qz258 Qz257 ProtectedGlobal Qz49f Qz12dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz18fe.

(* A scratch key can be read using the table links carried by Q. Give
   the setter both invariants at once, including at the first call. *)
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses (Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).

Theorem read_joint_at_allocations (root:prog 64)
(Checked:invariant_check pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) root=true)
(Q:state 64 F->Prop) t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->
(memory z=memory s \/(reached root entry (function_body guestFn_acct_empty)s /\
exists v,evaluate(function_body guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->
reached root entry site x ->calls_here site f args ->Qz1d0.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered call ->Q call ->Q z /\registered z /\forall a,watch a ->memory z a=memory call a) ->
(forall body x z v,(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->Q x ->Q z) ->
mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->
lower<=clock t ->(forall body x z v,(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->registered z /\forall a,watch a ->memory z a=memory x a) ->registered entry ->Q entry ->
Q t /\registered t /\forall a,watch a ->memory t a=memory entry a.
Proof.
intros FrameQ SetterQ WitnessQ M Run Time Witness Init InitialQ.
set(P:=fun s:state 64 F=>Q s /\registered s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Eq Dom Byte (Observe & (Gr & Cat) & W).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
pose proof Gr as(h & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[exact(FrameQ s z h h (conj Gr Cat) Fr (or_introl Mem) Observe)|].
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms (conj Gr Cat) Owned Room Fr _ _);now rewrite Gl|
intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,deployable_leaf f=true ->reached root entry site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut (Observe & Reg & W).
unfold deployable_leaf in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter ||apply bool_decide_spec in Storage.
+ destruct(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)as(Obs & R & K).
split;[exact Obs|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+ subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "ws_storage_root_of") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(Witness _ call z v (or_intror eq_refl) Root Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ call z v (or_intror eq_refl) Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "acct_empty") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(entry_reached root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(empty_account_floor (w2n h)call z _ Mx (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Ev I)as(top & Top & Grow).
destruct(empty_account_alignment call z _ Mx (ex_intro _ h(conj Ptr Al)) Ev I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(full_globals_sound k _ (preserves_key_sound k 5) (function_body guestFn_acct_empty) (Keys k K) call z _ (proj1 Mx) Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame (or_intror(conj Inside(ex_intro _ v Ev))) Observe)|].
split;[refine(registered_table_heap_frame call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite <-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,account_witness_site q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->
launch_flow r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut (Observe & Reg & W);apply account_witness_site_exact in Match;subst q.
destruct(witness_flow_return x z r (path_code _ _ (proj1 M) _ _ At) Ev Flow)as[v ->].
destruct(Witness _ x z v (or_introl eq_refl) At Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ x z v (or_introl eq_refl) At Ev Cut Reg Observe)|].
exact(conj R (fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:preserves_phrase root entry P root).
{ apply(mapped_invariant_check root entry P pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms (arithmetic_read_only_sound no_reads no_reads_sound p Pure s z o (proj1 Ms) Ev) D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(entry_reached root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(checked_phrase_tree root entry P lower account_witness_site deployable_leaf M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia)
(Same x (set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At) eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl))) Run I).
Qed.
End Registration.
End Qz34c3.

Module Qz34c4.
Import Qz18bb Qz176e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd80 Qz1f10 Qz1a8e Qz1f11 Qz1f13 Qz1a59 Qz84d Qz18c3 Qz13fc Qzd77 Qz1507 Qz1509 Qz1566 Qz152a Qz84b Qz12c Qzd Qz258 Qzb Qzd7d Qz96 Qzd79 Qz1e Qz15da Qzc45 Qzd78 Qzf0f Qz1569 Qzd81 Qz819 Qza12 Qzd7a Qz848 Qz1a0 Qza0c Qzd7b Qz89e Qz145a.
Import Qz1f12.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem registered_mark_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet (w2n stop-w2n packet) ->
mark_slot s bs tx dst ->supported_mark s owns dst key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_heap t bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet (w2n stop-w2n packet) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M (Runtime & Cat) Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(mark_tables s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Packet & IndexGap).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
- destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(split_mark s bs tx dst old fresh Block Tx Slot)as(front & item & post & ListEq & Di & WhichItem & Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(widen_mark s hp owns extended item key (fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence) RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(mark_directory_insert s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit (Strong item Item WhichItem)
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
destruct(Replace arrays)as(oldNew & freshNew & NewList & Bind & FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
destruct Packet as((p & size & Cover & L & R) & Sep).
split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep].
Qed.
End Qz34c4.

Module Qz34c5.
Import Qz483 Qz30f.
Import List.
Import Qz9b.
Import Qzd7d Qz176e.
Import ListNotations.
Import Qz819 Qz1d0 Qz487 Qza0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz987 Qz988 Qz84d Qzd Qzb Qz1904 Qz12dc Qz1e Qz2ef Qz81c Qz95a Qz3208 Qz1a91 Qzf Qz848 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Parameters.
Import Qzd80 Qz1f11 Qz1f12 Qz1a8f Qz1a8e Qzd77 Qz12c Qz96 Qzc45 Qz34c4 Qz18bb Qzd81 Qzf20 Qza12 Qz1a0 Qzd7b Qz89e Qze32 Qz18b3 Qze6a Qzf0f Qz1a72.

(* Select the actual linked row. Its width is determined by the field
   read by the getter, including on an empty account table. *)
Lemma scratch_account_key {F}(s:state 64 F)bs tx msg fence first owns dst key:
runtime_tables_owning s bs tx msg fence first owns ->caller_table_links s ->
(gas_cell s tx 8=Word dst \/gas_cell s bs 72=Word dst) ->
w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
query_tx_key s dst key.
Proof.
intros (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Links Slots Hi Fit.
destruct(Links bs tx Bs Ts)as(_ & Fields & hb & br & Pb & Sb & Rb & Wb).
destruct Slots as[T|B].
- set(spec:=Build_record_table 8 20 24 32).
assert(I:List.In spec tx_rows)by(left;reflexivity).
destruct(Fields spec I)as(h & q & P & S & Tr).
change(gas_cell s tx 8=Word(table_address q))in S.
rewrite S in T;injection T as <-.
destruct(row_binding_member s tx tx_rows fresh spec Tx I)as(pre & r & post & Eq & (_ & Field) & Width & _).
change(gas_cell s tx 8=Word(table_address r))in Field.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(reusable_address_unique s hp h r q (proj1(proj1 Gr r In))(proj1 Tr));congruence).
subst r;exists h,q;split;[exact P|split;[reflexivity|split;[exact Tr|left;split;[exact Hi|now rewrite Width]]]].
- rewrite(proj2 Sb)in B;injection B as <-.
exists hb,br;split;[exact Pb|split;[reflexivity|split;[exact Rb|left;split;[exact Hi|now rewrite Wb]]]].
Qed.

Theorem linked_getter_setters {F} deploy (Source:creation_read_root deploy)(en:state 64 F) lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) arg:
mapped en ->(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")arg ->
(forall (call:state 64 F) dst,runtime_tables_owning call bs tx msg fence first owns ->caller_table_links call ->
(gas_cell call tx 8=Word dst \/gas_cell call bs 72=Word dst) ->query_tx_key call dst arg) ->
forall site args x body ls rt r z,
reached deploy en site x ->calls_here site (strlit "htab_set") args ->
Qz1d0.entry_call x (strlit "htab_set") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links call ->caller_table_links z /\
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->Qz819.contained_word b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination deploy en call Source (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof Reg as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(creation_read_key deploy en call arg key Source (proj1 M) Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links (or_introl Slot))as Q.
split.
+ exact(payment_runtime_set_by call z bs tx msg fence first owns false (Build_record_table 8 20 24 32)
dst arg (n2w 1) v Reg B T0 Links ltac:(intro E;discriminate E) ltac:(left;reflexivity)
Slot Mx Dst Key Val (or_introl Q) Ev).
+ refine(registered_mark_set call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg (n2w 1) v owns
Sub Mx Live _ (linked_mark_support call owns dst arg Q) Dst Key Val Ev).
right;exists (Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as <-;pose proof(creation_read_key deploy en call arg key Source (proj1 M) Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links (or_intror Slot))as Q.
split.
+ exact(payment_runtime_set_by call z bs tx msg fence first owns true account_index_table
dst arg (n2w 1) v Reg B T0 Links (fun _=>eq_refl) ltac:(apply in_or_app;right;left;reflexivity)
Slot Mx Dst Key Val (or_introl Q) Ev).
+ exact(registered_mark_set call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg (n2w 1) v owns
Sub Mx Live (or_introl Slot) (linked_mark_support call owns dst arg Q) Dst Key Val Ev).
Qed.
End Qz34c5.

Module Qz34c6.
Import HostMemory.
Import Qz1a8f Qz96 Qz12c.
Import Qz9b Qz34c3 Qz34c5.
Import Qz3206.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18e8 Qzd80 Qzd77 Qzd Qzb Qz1904 Qzd7d Qz45e Qz26 Qz483 Qz1e Qz18ea Qz2ef Qz7ca Qz81c Qz30f Qz1d0 Qz1a8a Qz3207 Qz18fe Qz18bb Qz18d5 Qz1e3 Qzf20 Qzf Qz15 Qzdfe Qz1847 Qz18b3.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2d98 Qz2d99.
Section ReadLinks.
Variable deploy:prog 64.

Theorem linked_getter_links (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached Qz15.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->
(forall (call:state 64 HostMemory.HostMemory) dst,runtime_tables_owning call bs tx msg fence first owns ->caller_table_links call ->
(gas_cell call tx 8=Word dst \/gas_cell call bs 72=Word dst) ->query_tx_key call dst key) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(read_joint_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Included _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.Qz2d99.pre_getter_checked]) caller_table_links mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(payment_links_packet s t bs tx msg fence first h top owns h 0 (proj1 Reg) H T
(proj1 S) ltac:(lia) (or_intror eq_refl) B G Dom Byte (fun a Bound _=>Keep a Bound) Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
destruct(linked_getter_setters deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L & R & _).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(payment_witness_links child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) U P (proj1 Reg) Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D (reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
Qed.

Theorem scratch_getter_links (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached Qz15.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Hi Fit Init Links.
refine(linked_getter_links Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key _ Init Links).
intros call dst R L S;exact(scratch_account_key call bs tx msg fence first owns dst key R L S Hi Fit).
Qed.
End ReadLinks.
End Qz34c6.

Module Qz34c7.
Import Qz483 Qz30f.
Import List.
Import Qz9b.
Import Qzd7d Qz176e.
Import ListNotations.
Import Qz819 Qz1d0 Qz487 Qza0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz987 Qz988 Qz84d Qzd Qzb Qz1904 Qz12dc Qz1e Qz2ef Qz81c Qz95a Qz3208 Qz1a91 Qzf Qz848 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Parameters.
Import Qzd80 Qz1f11 Qz1f12 Qz1a8f Qz1a8e Qzd77 Qz12c Qz96 Qzc45 Qz34c4 Qz18bb Qzd81 Qzf20 Qza12 Qz1a0 Qzd7b Qz89e Qze32 Qz18b3 Qze6a Qzf0f Qz1a72.


Import Qz307e Qz2276 Qz34c5 Qz11a8 Qza01 Qz1eda Qz265b.

(* Before each individual read mark, derive the query again using
   current rows. The account and block indexes can grow independently. *)
Lemma separated_account_query {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first dst key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
caller_table_links s ->w2n(block_key_address bs)+59<=w2n tx ->
(gas_cell s tx 8=Word dst \/gas_cell s bs 72=Word dst) ->
separated_block_account_key bs key ->query_tx_key s dst key.
Proof.
intros R Links Gap Slot Sep.
assert(Key:lookup_key s bs tx key).
{ destruct Sep as[Low|Hi];[|now left].
exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key
(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first R Links Gap)Low). }
destruct Key as[(Hi & Fit)|((h & a & H & A & Ra & _ & Ka) & (k & b & K & B & Rb & _ & Kb))].
- exact(scratch_account_key s bs tx msg fence first _ dst key R Links Slot Hi Fit).
- destruct R as(hp & os & fs & ws & P & Al & _).
unfold heap_ptr_at in H,K;rewrite P in H,K;injection H as <-;injection K as <-.
destruct Slot as[T|T].
+ exists hp,a;split;[exact P|split;[pose proof(proj2 A);congruence|]].
exact(conj Ra(read_query_phase true s hp a key Ra Al Ka)).
+ exists hp,b;split;[exact P|split;[pose proof(proj2 B);congruence|]].
exact(conj Rb(read_query_phase true s hp b key Rb Al Kb)).
Qed.
End Qz34c7.

Module Qz34c8.
Import Qzb.
Import Qz3206.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz21dd Qzd77 Qzd Qz190f Qzd7d Qz45e Qz200 Qz26 Qz1e Qz2ef Qz7ca Qz1928 Qz1d0 Qza14 Qz303e Qz3208 Qz3209 Qz303d Qz2db5 Qz2dab Qz18bb Qz18d5 Qz1e3 Qzf Qzd44 Qz15 Qza01 Qz1847 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz22cc Qz1a70 Qz265b Qz80b Qz81c Qz819 Qz3209 Qz3208 Qz18bb Qzf20 Qz18b3.
Import alignment.

Lemma created_address_owned {F}(s:state 64 F)bs tx msg fence first addr owns:
runtime_tables_owning s bs tx msg fence first owns ->owns addr 24 ->
aligned 3 addr ->owned_query 20 owns addr.
Proof.
intros(hp & os & fs & wm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) Own Al.
destruct(Bounds addr 24 Own)as(_ & _ & Hi).
assert(Fit:w2n addr+20<=dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Fit|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
intros a(j & J & ->);exists addr,24;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address addr 20 j Fit J).
pose proof(N.div_mod (w2n addr)8 ltac:(discriminate)).
pose proof(N.div_mod (w2n addr+j)8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n addr+j)8 ltac:(discriminate));lia.
Qed.

(* Join the CREATE reservation for this invocation only. The caller
   receives its original table ownership after the read. *)
Theorem created_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start (function_body guestFn_get_account) en ->reached Qz15.entry_call start (function_body guestFn_get_account) en ->
evaluate((function_body guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

has_word en(strlit "addr")key ->created_key en bs tx msg fence first key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg (Al & _ & X & RX & Address) (Reg & Cat) Links.
set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X Reg RX)as Both.
pose proof(created_address_owned en bs tx msg fence first key wide Both (or_intror Address) Al)as Query.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(B:wide bs 80)by(left;apply Included;left;left;left;left;auto).
assert(T:wide tx 72)by(left;apply Included;left;left;right;auto).
destruct(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room (fun p len R=>or_introl(Included p len R)) (ex_intro _ key(conj Arg Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) en lower bs tx msg fence first wide key
(path_mapped _ _ _ _ M Root) B T Arg Query) (conj Both Cat) Links)as((Rt & Ct) & Lt).
exact(conj(conj(runtime_subset mid bs tx msg fence first owns wide Rt (fun p len R=>or_introl R))Ct)Lt).
Qed.
End Qz34c8.

Module Qz34c9.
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
Import Qzd80 Qz18b7 Qz13fc Qzd77 Qz12c Qzd Qz1908 Qz1909 Qzb Qz18c6 Qzd7d Qz96 Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qz1a8a Qz1a91 Qz18bb Qz1907 Qzdf4 Qz1a0 Qz89e Qz18b3.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Theorem payment_account_jset {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped entry ->reached commit entry jset s ->has_word entry(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->reg s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
caller_table_links s ->caller_table_links t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).

destruct(commit_jset_operands entry s tx (proj1 M) At Ts)as(tab & arg & val & _ & Slot & Tab & Key & Value).
pose proof(modify_state_commit_journal_key entry s key (proj1 M) Addr At)as K0.
change(has_word s(strlit "key")key)in K0;unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer commit entry s t h log tab key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->gas_cell en tx i=gas_cell s tx i).
{ intros i Bound;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Field:gas_cell en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
apply(caller_table_links_frame fin t End).
refine(payment_runtime_set en fin bs tx msg fence first owns false modified_account_spec tab key val v (proj1 Ren)
ltac:(apply Base;left;left;left;left;auto) ltac:(apply Base;left;left;right;auto)
_ ltac:(intro FalseEq;discriminate FalseEq) Member Field (path_mapped _ _ _ _ M Visit) T K V (proj1 Q)(proj2 Q) Exec).
refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 (proj1 R) Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia.
Qed.
End Qz34c9.

Module Qz34ca.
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
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qzb Qz18c6 Qzd85 Qzd7d Qzd6c Qz1e Qz2ef Qz81c Qz1d0 Qza0 Qza1 Qz1a8b Qz34c9 Qz190a Qz18bb Qz18c0 Qz1e8d Qz1a0 Qzdfe Qz190b Qz18b3 Qz18c4.
Open Scope N_scope.

Import alignment.
Import panLang.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem payment_nonce_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
caller_table_links en ->commit_rows t tx fence /\reg t /\caller_table_links t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo J Cap Init Rows Run Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence /\reg s /\caller_table_links s).
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (C & R & W);split;[change(commit_rows(state_frame z)tx fence);now rewrite E|split].
- exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(caller_table_links_frame s z E W). }
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte ((S & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(carried_storage_before s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem].
- refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval (C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code Visit)as Bind.
destruct(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])
ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]) C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|]].
exact(payment_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])
ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]) Eval W).
- pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B (conj C(conj R W))). }
exact(observed_commit_return en t P ret Map Run Lift Same Writers (conj Rows(conj Init Links))).
Qed.
End Qz34ca.

Module Qz34cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18fe Qz18bb Qzf20 Qz1901 Qz1903 Qz18c3 Qz81c Qzd80 Qzd7d Qzd77 Qz2ef Qz1e Qz987 Qz988 Qzd24 Qzc45 Qz848 Qz84d Qz89e Qz1d0 Qz1dd Qz1e3 Qz30f Qz96 Qzb Qzf Qzd Qz1a0 Qz819 Qz1bd Qza1 Qz95a Qz1e2 Qz49f Qz12dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz18df Qz18dc Qz7f2 Qz310 Qz248 Qz850.
Import Qz1904 Qz34c5.
Local Abbreviation optional_body:=(function_body guestFn_get_account_optional).
Lemma optional_creation_read_key {F}(en u:state 64 F) key actual:
code en=guest_table ->has_word en(strlit "addr")key ->reached optional_body en setter u ->has_word u(strlit "key")actual ->actual=key.
Proof.
intros C Addr At Local;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents optional_body en u setter C ltac:(reflexivity) ltac:(reflexivity) At eq_refl)
as(site & x & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 deploy_reads_only) optional_body en site x C ltac:(first [exact(proj2 deploy_reads_only)|vm_compute;reflexivity]) Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
lazymatch goal with |- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(read_key_at_site optional_body en key C ltac:(first [exact deploy_read_path|vm_compute;reflexivity]) Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold matches_dispatch_set in Mark;destruct site;try discriminate Mark;
repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;
apply andb_true_iff in Mark as(_ & Args);apply matched_arguments in Args;
cbn[calls_here]in Here;destruct Here as[-> Eq];rewrite <-Eq,Args in Enter.
all:match type of Enter with context[table_arguments ?f]=>destruct(account_setter_entry x f _ _ _ (path_code _ _ C _ _ Visit) Enter)
as(_ & holder & dst & k & (_ & _ & _ & _ & Key & _) & Arg)end;
cbn [table_source] in Arg;unfold has_word in *;rewrite Key in Local;rewrite Arg in Word;injection Local as <-;now injection Word.
Qed.

Theorem optional_read_set_destination {F}(s u:state 64 F):
code s=guest_table ->reached optional_body s setter u ->
exists field holder tab key,(field=Qz987.transaction_reads \/field=block_reads) /\
field_table_entry u field holder tab key.
Proof.
intros C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents optional_body s u setter
C ltac:(reflexivity) ltac:(reflexivity) At eq_refl)as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 deploy_set_sites_checked) optional_body s site caller C ltac:(first [exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity]) Visit)as Good.
assert(Mat:deploy_fields args=true).
{ destruct site;cbn [calls_here]in Here;try contradiction;
destruct Here as[-> ->];change(negb(deploy_fields args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold deploy_fields in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:matches_table ?f ?xs=true |- _ =>
rewrite(matched_arguments f xs H)in Enter;
destruct(account_setter_entry caller f setter ls rt (path_code _ _ C _ _ Visit) Enter)
as(_ & h & tab & key & Fields & _);exists f,h,tab,key;auto end.
Qed.
Import Qz483 Qz30f.
Import List.
Import Qz9b.
Import Qzd7d Qz176e.
Import ListNotations.
Import Qz819 Qz1d0 Qz487 Qza0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz987 Qz988 Qz84d Qzd Qzb Qz1904 Qz12dc Qz1e Qz2ef Qz81c Qz95a Qz3208 Qz1a91 Qzf Qz848 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Parameters.
Import Qzd80 Qz1f11 Qz1f12 Qz1a8f Qz1a8e Qzd77 Qz12c Qz96 Qzc45 Qz34c4 Qz18bb Qzd81 Qzf20 Qza12 Qz1a0 Qzd7b Qz89e Qze32 Qz18b3 Qze6a Qzf0f Qz1a72.

(* Select the actual linked row. Its width is determined by the field
   read by the getter, including on an empty account table. *)
Theorem optional_linked_getter_setters {F}(en:state 64 F) lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) arg:
mapped en ->(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")arg ->
(forall (call:state 64 F) dst,runtime_tables_owning call bs tx msg fence first owns ->caller_table_links call ->
(gas_cell call tx 8=Word dst \/gas_cell call bs 72=Word dst) ->query_tx_key call dst arg) ->
forall site args x body ls rt r z,
reached optional_body en site x ->calls_here site (strlit "htab_set") args ->
Qz1d0.entry_call x (strlit "htab_set") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links call ->caller_table_links z /\
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->Qz819.contained_word b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached optional_body en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(optional_read_set_destination en call (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof Reg as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(optional_creation_read_key en call arg key (proj1 M) Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links (or_introl Slot))as Q.
split.
+ exact(payment_runtime_set_by call z bs tx msg fence first owns false (Build_record_table 8 20 24 32)
dst arg (n2w 1) v Reg B T0 Links ltac:(intro E;discriminate E) ltac:(left;reflexivity)
Slot Mx Dst Key Val (or_introl Q) Ev).
+ refine(registered_mark_set call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg (n2w 1) v owns
Sub Mx Live _ (linked_mark_support call owns dst arg Q) Dst Key Val Ev).
right;exists (Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as <-;pose proof(optional_creation_read_key en call arg key (proj1 M) Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links (or_intror Slot))as Q.
split.
+ exact(payment_runtime_set_by call z bs tx msg fence first owns true account_index_table
dst arg (n2w 1) v Reg B T0 Links (fun _=>eq_refl) ltac:(apply in_or_app;right;left;reflexivity)
Slot Mx Dst Key Val (or_introl Q) Ev).
+ exact(registered_mark_set call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg (n2w 1) v owns
Sub Mx Live (or_introl Slot) (linked_mark_support call owns dst arg Q) Dst Key Val Ev).
Qed.
Import HostMemory.
Import Qz1a8f Qz96 Qz12c.
Import Qz9b Qz34c3 Qz34c5.
Import Qz3206.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18e8 Qzd80 Qzd77 Qzd Qzb Qz1904 Qzd7d Qz45e Qz26 Qz483 Qz1e Qz18ea Qz2ef Qz7ca Qz81c Qz30f Qz1d0 Qz1a8a Qz3207 Qz18fe Qz18bb Qz18d5 Qz1e3 Qzf20 Qzf Qz15 Qzdfe Qz1847 Qz18b3.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2d98 Qz2d99.
Theorem optional_linked_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start optional_body en ->reached Qz15.entry_call start optional_body en ->
evaluate(optional_body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->
(forall (call:state 64 HostMemory.HostMemory) dst,runtime_tables_owning call bs tx msg fence first owns ->caller_table_links call ->
(gas_cell call tx 8=Word dst \/gas_cell call bs 72=Word dst) ->query_tx_key call dst key) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(read_joint_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Included _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
optional_body ltac:(vm_compute;reflexivity) caller_table_links mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(payment_links_packet s t bs tx msg fence first h top owns h 0 (proj1 Reg) H T
(proj1 S) ltac:(lia) (or_intror eq_refl) B G Dom Byte (fun a Bound _=>Keep a Bound) Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
destruct(optional_linked_getter_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L & R & _).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(payment_witness_links child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) U P (proj1 Reg) Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D (reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
Qed.
End Qz34cb.

Module Qz34cc.
Import Qz12c Qz1bd.
Import Qz1eda Qz1a8f.
Import HostMemory.
Import Qzb.
Import Qz3206.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz21dd Qzd77 Qzd Qz190f Qzd7d Qz45e Qz200 Qz26 Qz1e Qz2ef Qz7ca Qz1928 Qz1d0 Qza14 Qz303e Qz3208 Qz3209 Qz303d Qz2db5 Qz2dab Qz18bb Qz18d5 Qz1e3 Qzf Qzd44 Qz15 Qza01 Qz1847 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz22cc Qz1a70 Qz265b Qz80b Qz81c Qz819 Qz3209 Qz3208 Qz18bb Qzf20 Qz18b3.
Import alignment.

Import Qz307e Qz34cb Qz34c7 Qz1a91 Qz205c Qzd81 Qz1a72 Qz1a0 Qz2276.
Theorem registered_optional_key input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start (function_body guestFn_get_account_optional) en ->reached Qz15.entry_call start (function_body guestFn_get_account_optional) en ->
evaluate((function_body guestFn_get_account_optional),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

w2n(block_key_address bs)+59<=w2n tx ->
has_word en(strlit "addr")key ->(separated_block_account_key bs key \/created_key en bs tx msg fence first key) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Gap Arg Mode (Reg & Cat) Links.
destruct Mode as[Sep|(Al & Low & X & RX & Address)].
- refine(optional_linked_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg _ (conj Reg Cat) Links).
intros x dst R L S;exact(separated_account_query x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first dst key
(runtime_subset x bs tx msg fence first _ owns R (fun p len O=>Included p len (or_introl O))) L Gap S Sep).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X Reg RX)as Both.
assert(Resolve:forall (x:state 64 HostMemory.HostMemory) dst,runtime_tables_owning x bs tx msg fence first wide ->caller_table_links x ->
(gas_cell x tx 8=Word dst \/gas_cell x bs 72=Word dst) ->query_tx_key x dst key).
{ intros x dst R L S.
pose proof(receipt_lookup_indexes x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset x bs tx msg fence first _ wide R (fun p len O=>or_introl(Included p len (or_introl O)))) L Gap)as Ix.
destruct(created_key_reads x bs tx msg fence first key
(conj Al(conj Low(ex_intro _ wide(conj R(or_intror Address))))) (proj2(proj2 Ix)))as(T & B).
apply payment_resident_query.
destruct S as[Slot|Slot];[destruct T as(h & q & H & (_ & Eq) & Live & _ & Q)|destruct B as(h & q & H & (_ & Eq) & Live & _ & Q)];
exists h,q;refine(conj H(conj _(conj Live Q)));congruence. }
destruct(optional_linked_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room (fun p len R=>or_introl(Included p len R)) Arg Resolve (conj Both Cat) Links)
as((Rt & Ct) & Lt).
exact(conj(conj(runtime_subset mid bs tx msg fence first owns wide Rt (fun p len R=>or_introl R))Ct)Lt).
Qed.
End Qz34cc.

Module Qz34cd.
Import Qz483 Qz30f.
Import List.
Import Qz9b.
Import Qzd7d Qz176e.
Import ListNotations.
Import Qz819 Qz1d0 Qz487 Qza0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz987 Qz988 Qz84d Qzd Qzb Qz1904 Qz12dc Qz1e Qz2ef Qz81c Qz95a Qz3208 Qz1a91 Qzf Qz848 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Parameters.
Import Qzd80 Qz1f11 Qz1f12 Qz1a8f Qz1a8e Qzd77 Qz12c Qz96 Qzc45 Qz34c4 Qz18bb Qzd81 Qzf20 Qza12 Qz1a0 Qzd7b Qz89e Qze32 Qz18b3 Qze6a Qzf0f Qz1a72.

(* Select the actual linked row. Its width is determined by the field
   read by the getter, including on an empty account table. *)
Import Qz34bc Qz9a9 Qz9a8 Qz1186 Qz1183 Qz170b Qz1180 Qz1bd.
Section Marks.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Lemma registered_tx_read (s t:state 64 F) key phase:
mapped s ->G s ->heap_account_read phase s tx key ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->G t.
Proof.
intros M R (hp & item & H & Slot & Row & Size & Phase) Arg Run.
pose proof(proj1(proj1 R))as(h & os & fs & wm & Ptr & Al & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(heap_fold s hp h H Ptr)as ->.
destruct(returning_mark_read s t 8 "addr" tx (table_address item) key (proj1 M) Ts Slot Arg Run)
as(en & fin & ret & Dst & Key & Val & Entry & Ev & Exit).
destruct(cross s en Entry R)as(Live & Links).
assert(Mx:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(heap_account_read_frame phase s en tx key Entry (ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))
as(h0 & r & H0 & (_ & Eq) & Ready & _ & K).
pose proof(proj1 Live)as(hw & _ & _ & _ & P & A & _).
pose proof(heap_fold en h0 hw H0 P)as ->.
assert(S:gas_cell en tx 8=Word(table_address item))by(rewrite(f_equal(fun z=>gas_cell z tx 8)Entry:gas_cell en tx 8=gas_cell s tx 8);exact(proj2 Slot)).
assert(Q:query_tx_key en (table_address item) key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(read_query_phase phase en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- refine(proj1(registered_mark_set en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key (n2w 1) ret owns
Cover Mx Live _ (linked_mark_support en owns _ key Q) Dst Key Val Ev)).
right;exists (Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact S]].
- exact(payment_runtime_set_by en fin bs tx msg fence first owns false (Build_record_table 8 20 24 32)
(table_address item) key (n2w 1) ret (proj1 Live) ltac:(apply Cover;left;left;left;left;auto)
ltac:(apply Cover;left;left;right;auto) Links ltac:(intro E;discriminate E)
ltac:(left;reflexivity) S Mx Dst Key Val (or_introl Q) Ev).
Qed.

Lemma registered_block_read (s t:state 64 F) key ret:
mapped s ->G s ->heap_block_read s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M R (hp & item & H & Slot & Row & Size & Phase) Arg Run.
pose proof(proj1(proj1 R))as(h & os & fs & wm & Ptr & Al & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & v & actual & Entry & Exit & Bind & Dst & Key & Val & Ev).
unfold has_word in Bind,Arg;rewrite Arg in Bind;injection Bind as <-.
destruct(cross s en Entry R)as(Live & Links).
assert(Mx:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(heap_block_read_frame s en bs key Entry (ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))
as(h0 & r & H0 & (_ & Eq) & Ready & _ & K).
pose proof(proj1 Live)as(hw & _ & _ & _ & P & A & _).
pose proof(heap_fold en h0 hw H0 P)as ->.
assert(S:gas_cell en bs 72=Word(table_address item))by(rewrite(f_equal(fun z=>gas_cell z bs 72)Entry:gas_cell en bs 72=gas_cell s bs 72);exact(proj2 Slot)).
assert(Q:query_tx_key en (table_address item) key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(read_query_phase true en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- exact(proj1(registered_mark_set en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key (n2w 1) v owns
Cover Mx Live (or_introl S) (linked_mark_support en owns _ key Q) Dst Key Val Ev)).
- exact(payment_runtime_set_by en fin bs tx msg fence first owns true account_index_table
(table_address item) key (n2w 1) v (proj1 Live) ltac:(apply Cover;left;left;left;left;auto)
ltac:(apply Cover;left;left;right;auto) Links (fun _=>eq_refl)
ltac:(apply in_or_app;right;left;reflexivity) S Mx Dst Key Val (or_introl Q) Ev).
Qed.
End Marks.
End Qz34cd.

Module Qz34ce.
Import Qz483 Qz30f.
Import List.
Import Qz9b.
Import Qzd7d Qz176e.
Import ListNotations.
Import Qz819 Qz1d0 Qz487 Qza0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz987 Qz988 Qz84d Qzd Qzb Qz1904 Qz12dc Qz1e Qz2ef Qz81c Qz95a Qz3208 Qz1a91 Qzf Qz848 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Parameters.
Import Qzd80 Qz1f11 Qz1f12 Qz1a8f Qz1a8e Qzd77 Qz12c Qz96 Qzc45 Qz34c4 Qz18bb Qzd81 Qzf20 Qza12 Qz1a0 Qzd7b Qz89e Qze32 Qz18b3 Qze6a Qzf0f Qz1a72.


(* The catalog carries a strong table at each read-mark field. Resolve
   its address once, then use the same owned query for both updates. *)
Theorem owned_transaction_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret (owns:word 64->N->Prop) spec:
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links s ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->
owned_query (record_key_size spec) owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links t) /\
forall b len a,owns b len ->Qz819.contained_word b len a ->memory t a=memory s a.
Proof.
intros Sub M Reg Links Member Off Slot Query Tab K V Run.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(payment_runtime_set s t bs tx msg fence first owns false spec dst key value ret
(proj1 Reg) B T Links ltac:(discriminate) Member Slot M Tab K V (proj1 Query)(proj2 Query)Run)as Lt.
assert(Support:supported_mark s owns dst key).
{ intros hp r P Addr Ready;right.
destruct(proj2 Reg)as(h & parts & records & zones & old & fresh & index & H & _ & _ & Tx & Group & Strong & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(row_binding_member s tx _ _ spec Tx Member)as(xs & q & ys & Eq & (_ & Field) & Width & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(reusable_address_unique s h h r q Ready (proj1(proj1 Group q I)));congruence).
subst r;split;[apply Strong;[exact I|right;exists(record_offset spec);auto]|now rewrite Width]. }
destruct(registered_mark_set s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret owns
Sub M Reg (or_intror(ex_intro _ spec(conj Member(conj Off Slot)))) Support Tab K V Run)as(Rt & Keep).
exact(conj(conj Rt Lt)Keep).
Qed.
End Qz34ce.

Module Qz34cf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.

Import Qz34b8 Qz34ce Qz34bc Qz190f Qz18bb Qz18b3.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Theorem registered_get_code (s t:state 64 F)rv:
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+64<=w2n arr+128 ->G s ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->G t.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(registered_key_area u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_ & _ & _ & E & _);pose proof(w2n_lt tx);lia).
destruct(get_code_storage_key_transition s t key rv M Sk Fit Run)
as[(Same & Dom & Byte)|(u & mid & At & K & Gl & D & B & Write & Mark & Final & Dom & Byte)].
- exact(Frame s t M Inv (f_equal fst Same)(f_equal snd Same) Dom Byte).
- pose proof(registered_key_area s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read u mid 40 "k" tx (table_address q) key (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Bound:gas_cell en tx(record_offset spec)=Word(table_address q)).
{ change(gas_cell(state_frame en)tx 40=Word(table_address q));rewrite Entry;exact(proj2 Slot). }

pose proof(transient_query bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(owned_transaction_mark en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (table_address q) key (n2w 1) r owns spec
Cover Me (proj1 Ie)(proj2 Ie) Member ltac:(cbn;tauto) Bound Query Tab Key Val Ev)as(Done & _).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End (f_equal fst Final)(f_equal snd Final) Dom Byte).
Qed.
End Lookup.
End Qz34cf.

Module Qz34d0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz116d Qz1d87 Qz2250 Qz29ca Qz1a70 Qzd77 Qzd Qzb Qz1d90 Qz45e Qz26 Qz1186 Qz1183 Qz11a8 Qz116b Qz1e Qz95b Qze13 Qz2ef Qz7ca Qz1d0 Qz1170 Qzf2c Qza0 Qz33ed Qz33ee Qz33e9 Qz1e3 Qzd81 Qzf Qz15 Qza01 Qz1e2 Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz34c6 Qz34cf Qz34b8 Qz34bc Qz190f Qz18bb Qz18b3 Qz3206 Qzd7d Qzd80 Qz1847.
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Theorem registered_ext_lookup input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock ef ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->G ef.
Proof.
intros D start (out & Init & Path) U P Time Nib Sp Pl Early Addr Hi Fit Run Gex.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run,Path.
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
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(scratch_getter_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target
D U P Nib Sp Pl ltac:(lia) ltac:(lia)
(ex_intro _ out(conj Init(Qz1e3.reached_trans _ _ _ _ _ _ Path In)))
(Qz1e3.reached_trans _ _ _ _ _ _ At In) Body ltac:(lia) Room Cover eq_refl Hi Fit (proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(exists [(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.

pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof(proj1(proj1 Ge2)) as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(registered_get_code bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }

apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.
End Lookup.
End Qz34d0.

Module Qz34d1.
Import Qza1.
Import Qz13fa.
Import Qzd77 Qz31d3 Qz321f Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz1cd1 Qz21c4 Qz234a Qz192f Qz12c Qz257 Qzfaa Qz96 Qz136 Qz1bd3 Qzd6c Qz483 Qz1e Qz1c25 Qz1ac2 Qz30f Qz1d0 Qz3296 Qz31d6 Qzf Qze74 Qz15 Qz1a0 Qz1e2 Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz13fd Qz2ea6 Qz322b Qz34be Qz34bc Qz3342 Qz3302 Qzd77 Qz18bb Qz18b3 Qz190f Qzd7d Qz1a0 Qz9b Qza0 Qz819.

Import Qz34b8 Qz192d Qz1a8a Qz1d8a.
Import Qz3298 Qz13fc.
Import Qz34bf Qz1a8b Qzdfe Qz2270 Qz170b.
Import alignment.

(* The price suffix can allocate fresh buffers, but never changes the
   words below the old heap pointer. Compose at the exact heap boundary. *)
Lemma quiet_fresh_next (s x y:S):
fresh_step s x ->fresh_step x y ->fresh_step s y.
Proof.
intros(h & mid & [H P A L B T D E W] & K & Sx)
(q & top & [Q R Al U B1 T1 D1 E1 W1] & K1 & Sy).
pose proof(heap_fold x mid q P Q)as ->.
exists h,top;split.
- constructor;try assumption;try lia;try congruence.
intros a End;rewrite W1 by lia;exact(W a End).
- split;[intros k Ne;now rewrite K1,K|intros a Bound;now rewrite Sy,Sx].
Qed.

Lemma quiet_fresh_data (s x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
fresh_step s x ->fresh_step s y.
Proof.
intros G D E (h & top & [H P A L B T D0 E0 W] & K & Sx).
pose proof(f_equal fst G:memory y=memory x)as Mem.
pose proof(f_equal snd G:globals y=globals x)as Gl.
exists h,top;split.
- constructor;[exact H|unfold heap_ptr_at;now rewrite Gl|exact A|exact L|now rewrite Gl|now rewrite Gl|congruence|congruence|intros;now rewrite Mem,W].
- split;[intros;now rewrite Gl,K|intros;now rewrite Mem,Sx].
Qed.

Section Quiet.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).

Lemma quiet_fresh_init (s:S):Reg s ->fresh_step s s.
Proof.
intros ((R & _) & _).
pose proof(proj1 R)as(h & os & fs & wm & Ptr & Al & Max & _).
exists h,h;split;[constructor;auto;lia|auto].
Qed.

Lemma quiet_fresh_registration (s t:S):
owns packet bytes ->w2n msg+176<=w2n packet ->mapped s ->Reg s ->fresh_step s t ->Reg t.
Proof.
intros Owned Room M ((R & Links) & C)(hp & top & Frame & Keys & _).
assert(A:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;discriminate).
assert(I:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(apply Keys;discriminate).
split.
- split.
+ exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M R Owned Room Frame A I).
+ exact(payment_runtime_frame s t bs tx msg fence first owns hp top (proj1 R) Frame Links).
- destruct Frame as[H T Al Bounds _ _ D B Keep].
pose proof(proj1 R)as(h & os & fs & wm & Ptr & _ & _ & _ & Fit & Fm & Mf & Limit & _).
pose proof(heap_fold s hp h H Ptr)as ->.
refine(covered_band dir tx (w2n arr+128) sel s t M C _ D B A I _).
+ intros q Q;rewrite(heap_fold s hp q H Q);exists top;exact(conj T(proj1 Bounds)).
+ intros b len _ _ End a (_ & L);apply Keep;lia.
Qed.
End Quiet.
End Qz34d1.

Module Qz34d2.

Import Qz31d3 Qz3274 Qz3169.
Import alignment.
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
Import Qz116d Qz2270 Qz21e1 Qz1a70 Qzd77 Qzf1f Qzd Qzb Qzfa2 Qze93 Qz1b30 Qz200 Qz136 Qz36a Qz490 Qzfc5 Qz26 Qzd6c Qz483 Qz208d Qz1f44 Qz2ef3 Qz2efa Qz2ef7 Qz2ef4 Qz1f40 Qz11ca Qz1e Qz95b Qz13b8 Qz2ef Qz7ca Qz1928 Qz1d0 Qz130e Qz1170 Qzf2c Qza0 Qz329a Qz31cf Qz30d5 Qz3223 Qz30e6 Qz31d6 Qz1e3 Qzd81 Qzf Qz15 Qza01 Qz1a0 Qz1e2 Qz1ae9 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz34d1 Qz34bf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section TrackCache.
Context (cacheTag:storage_pin).
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Context (sys:S)(lower:N)(ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Index:=(fun x=>fixed_read_seed x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
Definition quiet_code_registration:=
forall en z v,reached frame_dispatch_call sys ec en ->lower<=clock z ->
Index en ->Layout en ->Reg en ->evaluate(ec,en)=(Some(panSem.Return v),z) ->Reg z.

Lemma registered_price_read input ctxt s0 k ex ef v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys cost_program ex ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock ef ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->
Index ex ->evaluate(cost_program,ex)=(Some(panSem.Return v),ef) ->
Layout ex ->Reg ex ->quiet_code_registration ->Reg ef.
Proof.
intros D start Sys Visit U P Time Before After Fe Gap Ix (target & Sponge & Order & (RM & Cache & Idx) & Addr & Target) Run Seed Init Code.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in *.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Q:=fun y:S=>rjbL ex ev rec y /\exists z,mapped z /\ Reg z /\ fresh_step z y).
enough(Result:Q ef).
{ destruct Result as(_ & z & Mz & Rz & Step).
exact(quiet_fresh_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z ef Owned Room Mz Rz Step). }
refine(price_suffix ex ef v Q Mx Run _ (fun x H=>proj2(proj2(proj1 H))) _ _).
- intros x y E Dom B (Bx & z & Mz & Rz & Step).
split;[exact(rjbL_data ex x y ev rec E Bx)|].
exists z;exact(conj Mz(conj Rz(quiet_fresh_data z x y E Dom B Step))).
- intros x y Step (Bx & z & Mz & Rz & Prior).
split;[exact(fresh_light x y ex ev rec Fe Gap Step Bx)|].
exists z;exact(conj Mz(conj Rz(quiet_fresh_next z x y Prior Step))).
-
intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached cost_program ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(light_ext_code input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data ex ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W & Buf).
split.
+ exact(conj W(conj Buf(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
+ assert(Rz:Reg z).
{ refine(Code en z val (reached_trans _ _ _ _ _ _ Visit In) ltac:(lia) _
(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed) _ Body).
* exists target;exact(conj Sponge(conj Order(conj
(conj(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(conj(linked_cache_state_frame ex en _ _ eq_refl Cache)(read_indexes_state_frame ex en _ _ eq_refl Idx)))
(conj eq_refl (lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl))))).
* exact(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room ex en Mx ltac:(repeat split;reflexivity) Init). }
exists z;exact(conj(mapped_preserved _ _ _ _ Body Mx)(conj Rz
(quiet_fresh_init bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z Rz))).
Qed.

Lemma registered_code_site input ctxt s0 k ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped sys ->frame_record ev ->w2n rec+104<=w2n ev ->quiet_code_registration ->
forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached frame_dispatch_call sys p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->Reg x ->Qz1d0.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
Index(set_locals ls(dec_clock x)) ->Reg z.
Proof.
intros D start Site U P Before After Ms Fr Gap Code f args x p ls rt out z Kind Reach Bx Old Rx Enter Eval Good Lz Idx.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=guest_table)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
pose proof(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room x en Men ltac:(repeat split;reflexivity) Rx)as Ren.
destruct Enter as(vs & _ & Found & _).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(Code en z rv Reach Lz Idx Len Ren Eval).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(registered_price_read input ctxt s0 k en z rv ev rec D Site Reach U P Lz Before After Fr Gap
(rjbL_data en x en ev rec eq_refl Bx) Idx Eval Len Ren Code).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(price_error_free en z ex C Eval).
Qed.

End TrackCache.
End Qz34d2.

Module Qz34d3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz116d Qz1d87 Qz2250 Qz29ca Qz1a70 Qzd77 Qzd Qzb Qz1d90 Qz45e Qz26 Qz1186 Qz1183 Qz11a8 Qz116b Qz1e Qz95b Qze13 Qz2ef Qz7ca Qz1d0 Qz1170 Qzf2c Qza0 Qz33ed Qz33ee Qz33e9 Qz1e3 Qzd81 Qzf Qz15 Qza01 Qz1e2 Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz34c6 Qz34cf Qz34b8 Qz34bc Qz190f Qz18bb Qz18b3 Qz3206 Qzd7d Qzd80 Qz1847.
Import Qz34d0 Qz34d2 Qz34bf Qz3427 Qz33ed Qz3342 Qz3302 Qz31cd Qz2ef7 Qz200 Qz490 Qz1a0 Qz30e6 Qz819 Qz257 Qz13fa Qz13fc Qzc8c Qzf20 Qza12.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.


Definition heap_lookup_registration (start:S) lower:=
forall en z v target,under_output start(function_body guestFn_get_account)en ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
has_word en(strlit "addr")target ->
heap_account_read true en tx target ->heap_block_read en bs target ->G en ->G z.

Lemma registered_relative_code input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start(function_body guestFn_ext_code_of)ex ->
lower<=clock ef ->w2n(block_key_address bs)+64<=w2n arr+128 ->
has_word ex(strlit "addr")target ->heap_account_read true ex tx target ->heap_block_read ex bs target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->
heap_lookup_registration start lower ->G ef.
Proof.
intros D start (out & Init & Path) Time Early Addr TKey BKey Run Gex Getter.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Init Path)as At.

assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run,Path.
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
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(Getter en z v1 target
(ex_intro _ out(conj Init(Qz1e3.reached_trans _ _ _ _ _ _ Path In)))
Body ltac:(lia) eq_refl (heap_account_read_frame true ex en tx target eq_refl TKey)
(heap_block_read_frame ex en bs target eq_refl BKey) Gen)as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(exists [(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.

pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof(proj1(proj1 Ge2)) as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(registered_get_code bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }

apply(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.

Theorem quiet_code_from_getter input ctxt s0 k lower sys (sel:word 64->N->Prop) cacheTag workspace kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start frame_dispatch_call sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n bs<=w2n arr+128 ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall p len,sel p len ->owns p len) ->
heap_lookup_registration start lower ->
quiet_code_registration cacheTag bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel sys lower workspace kb X.
Proof.
intros D start (out & Init & Path) U P Nib Sp Pl Low Early Sub Getter ex ef v Reach Time
(target & Sponge & Order & (RM & Cache & Idx) & Addr & Lookup) _ (Reg & Covered) Run.
assert(Origin:under_output start(function_body guestFn_ext_code_of)ex)
by(exists out;exact(conj Init(Qz1e3.reached_trans _ _ _ _ _ _ Path Reach))).
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Init(Qz1e3.reached_trans _ _ _ _ _ _ Path Reach))as At.
split.
- destruct Lookup as[(Hi & Fit)|(T & B)].
+ exact(registered_ext_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Cover Room Bounds input ctxt s0 k ex ef v lower target D Origin U P Time Nib Sp Pl Early Addr Hi Fit Run Reg).
+ exact(registered_relative_code input ctxt s0 k ex ef v lower target D Origin Time Early Addr T B Run Reg Getter).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel ex ef Mx Covered _ Dom Byte _ _ _).
+ intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_ext_code_of) ex ef (w2n hp) _ (proj1 Mx)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_ext_code_of,ex)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_ext_code_of,ex)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ intros p len O Above _ q Cell.
destruct Cell as(L & H).
refine(proj1(history_ext_lookup input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first target
D At U P Time Sponge RM Cache Idx Order Addr Lookup Run ex q ltac:(lia) _)).
split;[reflexivity|exists owns;split;[exact(proj1(proj1 Reg))|]].
split;[lia|exists p,len;exact(conj(Sub p len O)(conj L H))].
Qed.
End Lookup.
End Qz34d3.

Module Qz34d4.
Import Qz848 Qz1e2.
Import Qz265b Qzf2c.
Import HostMemory.
Import Qz1a8f Qz96 Qz12c.
Import Qz9b Qz34c3 Qz34c5.
Import Qz3206.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18e8 Qzd80 Qzd77 Qzd Qzb Qz1904 Qzd7d Qz45e Qz26 Qz483 Qz1e Qz18ea Qz2ef Qz7ca Qz81c Qz30f Qz1d0 Qz1a8a Qz3207 Qz18fe Qz18bb Qz18d5 Qz1e3 Qzf20 Qzf Qz15 Qzdfe Qz1847 Qz18b3.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2d98 Qz2d99.
Import Qz34cd Qz34bc Qz1183 Qz1186 Qz1184 Qzd81 Qzdff Qz1a70 Qz1abb Qzea8 Qz9a8 Qz2c1 Qzd0f Qz9cc Qz89e Qza0 Qz95b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation tail:=(after_account_mark opt).
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Theorem registered_heap_optional input ctxt s0 k lower (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start opt s ->evaluate(opt,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
has_word s(strlit "addr")key ->heap_account_read true s tx key ->heap_block_read s bs key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Origin Run Time Addr Phase Block R.
pose proof Origin as(out & Init & Path).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root opt s)as Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
set(builder:=BuilderKeyBuffer buf)in *.
assert(Tables:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first).
{ exact(runtime_subset s bs tx msg fence first _ owns (proj1(proj1 R)) (fun b len W=>Cover b len (or_introl W))). }
pose proof Run as Whole.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
pose proof(registered_tx_read bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover s u key true Ms R Phase Addr Mark)as Gu.
destruct(heap_account_read_mark true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(transaction_read_keeps_heap_block s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Block (or_introl eq_refl) Ms Addr Mark)as BlockU.
assert(AtTail:reached opt s tail u).
{ exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Ms AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(cross u t Same Gu).
- apply(cross last t Exit).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(registered_tx_read bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover mark marked key false Mm
(cross u mark Entry Gu)(heap_account_read_frame false u mark tx key Entry PhaseU) AddrM MarkM)as Gz.
pose proof(transaction_read_keeps_heap_block mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Rm (heap_block_read_frame u mark bs key Entry BlockU) (or_introl eq_refl) Mm AddrM MarkM)as BlockZ.
pose proof(path_mapped _ _ _ _ Ms AtBlock)as Mz.
destruct(block_lookup_frame_reached_read _ _ marked last key value AtBlock (proj1 Mz)
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)
as[Frame|(m & z & before & done_ & v & AtMark & E & K & Write & Next & _ & Witness & Body & End)].
+ exact(cross marked last Frame Gz).
+ apply(cross done_ last End).
pose proof(registered_block_read bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover m z key v
(path_mapped _ _ _ _ Ms AtMark) (cross marked m E Gz)
(heap_block_read_frame marked m bs key E BlockZ) K Write)as Gm.
destruct(cross z before Next Gm)as(Reg & Links).
destruct(under_output_nibble input ctxt s0 k _ s _ before pl D Origin Witness Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root Witness)as At.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Whole Body))as Cut.
split.
* exact(account_witness_mode false _ input ctxt s0 k before done_ lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib value owns
(or_introl eq_refl) Prefix D At Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Body Cut).
* exact(payment_witness_links _ input ctxt s0 k before done_ lower bs tx msg fence first nib value owns (or_introl eq_refl) Prefix D
At Bound ltac:(lia) U P (proj1 Reg) Body Cut Links).
Qed.
End Lookup.
End Qz34d4.

Module Qz34d5.
Import Qz34cc Qz22cc Qz1a70 Qz2448 Qza01.
Import Qz848 Qz1e2.
Import Qz265b Qzf2c.
Import HostMemory.
Import Qz1a8f Qz96 Qz12c.
Import Qz9b Qz34c3 Qz34c5.
Import Qz3206.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18e8 Qzd80 Qzd77 Qzd Qzb Qz1904 Qzd7d Qz45e Qz26 Qz483 Qz1e Qz18ea Qz2ef Qz7ca Qz81c Qz30f Qz1d0 Qz1a8a Qz3207 Qz18fe Qz18bb Qz18d5 Qz1e3 Qzf20 Qzf Qz15 Qzdfe Qz1847 Qz18b3.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2d98 Qz2d99.
Import Qz34cd Qz34bc Qz1183 Qz1186 Qz1184 Qzd81 Qzdff Qz1a70 Qz1abb Qzea8 Qz9a8 Qz2c1 Qzd0f Qz9cc Qz89e Qza0 Qz95b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation tail:=(after_account_mark opt).
Import Qz34d3 Qz34d4 Qzafe Qz1d5 Qzc41 Qz2e9 Qz1cd0 Qza27 Qzb1 Qz45f Qz156d Qz1a8b Qz13fc.
Import extra.
Import finite_map.
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Theorem registered_paid_getter input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->
w2n(block_key_address bs)+59<=w2n tx ->
forall s t ret key,under_output start(function_body guestFn_get_account)s ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
has_word s(strlit "addr")key ->readable_key bs tx msg fence first s key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room Gap s t ret key (out & Init & Path) Run Time Addr Key R.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root (function_body guestFn_get_account) s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Tm:G mid).
{ pose proof(cross s en eq_refl R)as Re.
refine(registered_optional_key input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid value key
D U P Nib Sp Pl Floor Arr _ (reached_trans _ _ _ _ _ _ Root Read) Get _ Room Cover Gap _ _ (proj1 Re)(proj2 Re)).
- exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm.
- destruct Key as[K|K];[now left|right].
exact(created_key_keep s en bs tx msg fence first key (preserve_reservations_frame s en _ _ _ _ _ eq_refl) K). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(cross u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account) s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg & Links).
pose proof(proj1 Reg)as(hp & os & fs & wm & Ptr & Align & High & L1 & L2 & L3 & L4 & L5 & _).
destruct(Qz156d.returning_empty_account_heap_frame start b u hp Map (Qz45f.declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia) Empty)as(next & Alloc & Keys).
split.
- refine(registered_table_heap_frame b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next
(path_mapped _ _ _ _ Ms At) Reg (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Alloc _ _);apply Keys;cbn;tauto.
- exact(payment_runtime_frame b u bs tx msg fence first owns hp next (proj1 Reg) Alloc Links).
Qed.
End Lookup.
End Qz34d5.

Module Qz34d6.
Import Qza0 Qz1a0 Qz200 Qz3437 Qz34bf Qz3342 Qz819 Qz257 Qzc8c Qz13fa Qz1197 Qzd6c.
Import HostMemory.
Import Qz45f.
Import Qz34c2 Qz34c6 Qz34c7 Qz265b Qza01 Qz1eda Qz12c Qz34c8 Qz1a70 Qz18d2 Qz2448.
Import Qz3206.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd80 Qzd77 Qzd Qzb Qz190f Qz2d98 Qzd7d Qz45e Qz26 Qz1e Qz2ef Qz7ca Qz81c Qzd78 Qz1d0 Qz3208 Qz3209 Qz1a8b Qz34ca Qz190a Qz2db6 Qz18bb Qz18d5 Qz2db8 Qz2d99 Qz1e3 Qzf Qz15 Qz190b Qz1ed3 Qz1ede Qz1847 Qz18b3.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Opaque evaluate guest_table guestAst.

Import Qz34bc Qz34d5 Qzf20 Qz240d Qz2360 Qz22cc Qz95b Qz13fc.
Local Abbreviation increment:=(function_body guestFn_increment_nonce).

(* A created address can have its own reservation. Hold it across
   get_account, allocation and the journal commit, then restrict back. *)
Theorem registered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start increment en ->reached Qz15.entry_call start increment en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "addr")key ->readable_key bs tx msg fence first en key ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->reg en ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor (out & Init & Path) Root Room Sub Arg Key Names Geo GapKey Reg Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Extend:exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
runtime_tables_owning en bs tx msg fence first wide /\
(owned_query 20 wide key \/separated_block_account_key bs key)).
{ destruct Key as[Sep|(Al & Low & X & RX & Address)].
- exists owns;exact(conj(fun _ _ H=>H)(conj(proj1 Reg)(or_intror Sep))).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X (proj1 Reg) RX)as Both.
exists wide;exact(conj(fun _ _ H=>or_introl H)(conj Both
(or_introl(created_address_owned en bs tx msg fence first key wide Both (or_intror Address) Al)))). }
destruct Extend as(wide & Incl & Both & Query).
assert(Cover:forall b len,base b len ->wide b len)by(intros;apply Incl;now apply Sub).
set(G:=fun x:state 64 HostMemory.HostMemory=>registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\caller_table_links x).
assert(Ge:G en)by exact(conj(conj Both(proj2 Reg))Links).
assert(Read:forall g z v,reached increment en getter g ->state_frame g=state_frame en ->
has_word g(strlit "addr")key ->evaluate(getter,g)=(Some(panSem.Return v),z) ->G z).
{ intros g z v At E Addr Get.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Time.
refine(registered_paid_getter bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide Cover
input ctxt s0 k lower D U P Nib Sponge Bl Floor Arr Room GapKey g z v key
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path At))) Get ltac:(lia) Addr _
(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en g E Ge)).
destruct Key as[Sep|Created];[now left|right].
exact(created_key_keep en g _ _ _ _ _ _ (preserve_reservations_frame en g _ _ _ _ _ E) Created). }
unshelve epose proof(nonce_to_commit_full en t ret key Me Arg _ Run)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Addr Get.
destruct(proj1(proj1(Read g z val V E Addr Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Rz & Lz).
pose proof(mapped_preserved _ _ _ _ Get (path_mapped _ _ _ _ Me Visit))as Mz.
destruct Fresh as[H T Al Span Keys Dom Byte Keep High].
assert(Gu:G u).
{ split;[|exact(payment_runtime_frame z u bs tx msg fence first wide hp top (proj1 Rz) Frame Lz)].
refine(registered_table_heap_frame z u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mz Rz
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Frame _ _);apply Keys;discriminate. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Time.
pose proof(creation_journal_reached increment en _ u log (proj1 Me) ltac:(split;vm_compute;reflexivity) At Names)as J.
pose proof(destruct_account_commit input ctxt s0 k u last lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key v
D (reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At) A Query Cover Room J Geo (proj1 Gu) Body ltac:(lia) (proj2 Gu))as Final.
destruct(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide last t End Final)as((Tables & Cat) & L).
exact(conj(conj(runtime_table_restriction t bs tx msg fence first wide owns Incl Tables)Cat)L).
Qed.

Theorem covered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key d (sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start frame_dispatch_call d ->reached frame_dispatch_call d increment en ->
indexed_transfer_tables en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall b len,sel b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "addr")key ->readable_key bs tx msg fence first en key ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n log ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
Q en ->Q t.
Proof.
intros D start base U P Nib Sponge Bl Arr Floor (out & Init & Path) Visit Ix Sub Room Cover Arg Key Names Geo Gap Run Time Q (Reg & Covered).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
split.
- exact(registered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key
D U P Nib Sponge Bl Arr Floor (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path Visit))) At Room Cover Arg Key Names Geo ltac:(destruct Geo as(BL & LB & BA & AT & AF);lia) (proj1 Reg) Run Time (proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT & _ & ByteT & _).
refine(covered_band dir tx (w2n arr+128) sel en t Ms Covered _ DomT ByteT _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Hptr & _ & Max & _).
unfold heap_ptr_at in Hptr,H0;rewrite Hptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_increment_nonce) en t (w2n hp) _ (proj1 Ms)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp & Hnew & Span).
exists newhp;exact(conj Hnew(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_increment_nonce,en)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_increment_nonce,en)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
* intros b0 len Own High End watch Cell.
destruct Geo as(BL & LB & BA & AT & AF).
pose proof(proj1(proj1 Reg))as(_ & _ & _ & _ & _ & _ & _ & _ & TxFence & FenceMsg & _).
refine(history_nonce_word owns b0 len watch input ctxt s0 k d en t key lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ret
D Root Visit U P Ms Ix Arg Key (proj1 Names) ltac:(lia) Run Time (proj1(proj1 Reg)) (Sub b0 len Own) Cell _ _ _ _);
unfold contained_word in Cell;lia.
Qed.
End Qz34d6.

Module Qz34d7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import Qz9a8 Qzd80 Qz18b7 Qz2e9 Qz2c1 Qzd77 Qz12c Qzd Qzb Qz2d8d Qz1904 Qzd7d Qz1e Qz17aa Qz2041 Qz169d Qza0 Qza1 Qz1a91 Qz18bb Qz18c0 Qz18d2 Qzf20 Qzf Qza12 Qz848 Qzd7b Qz89e Qzc7 Qz18b3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem payment_mark_body {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
deployable_key_region s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
caller_table_links s ->caller_table_links t.
Proof.
intros regular reg Base M (Tables & Cat)(key & extra & Local & Group & Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh spec Tx Member)as(pre & stored & post & Rows & (Slot & _)).
change(evaluate(Seq(mark_read_call 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence (mark_read_call 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid & Mark & Tail);apply return_zero_state in Tail;subst t.
destruct(returning_mark_read s mid 56 "addr" tx (table_address stored)key(proj1 M)Ts Slot Local Mark)
as(en & fin & value & Dst & K & V & Entry & E & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en tx 56=Word(table_address stored)).
{ change(gas_cell(state_frame en)tx 56=Word(table_address stored));rewrite Entry;exact(proj2 Slot). }
intro Links.
assert(G:runtime_tables_owning en bs tx msg fence first wide).
{ exact(proj1(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(L:caller_table_links en)by exact(caller_table_links_frame s en Entry Links).
apply(caller_table_links_frame fin (empty_locals mid) Exit).
exact(payment_runtime_set en fin bs tx msg fence first wide false spec (table_address stored) key (n2w 1) value G
ltac:(left;apply Base;left;left;left;left;auto) ltac:(left;apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq) Member Cell Me Dst K V (proj1 Query)(proj2 Query) E).
Qed.
Theorem payment_mark_call {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
creation_key_at_route en bs tx msg fence first owns ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
caller_table_links s ->caller_table_links t.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(creation_key_data en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key & extra & Field & Gr & Operand).
assert(LocalKey:has_word s(strlit "target")key).
{ apply Named;unfold gas_cell in *;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & (args & Actual & Lookup & Tick) & Execute & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(call:=set_locals ls(dec_clock s))in *.
assert(Reg:reg call)by(exact(registered_message_frame s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:runtime_tables_owning call bs tx msg fence first wide).
{ pose proof Gr as(h & os & fs & ws0 & Ptr & A & Max & _).
exact(reserved_tables_across_older_frame s call bs tx msg fence first h h _ Gr Ptr Ptr A
(conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:deployable_key_region call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(runtime_table_restriction call bs tx msg fence first wide (fun b len=>wide b len \/False) ltac:(intros b len [B|[]];exact B) Group).
- destruct Operand as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C)]. }
intro Links.
apply(caller_table_links_frame fin (set_locals(locals s)fin) eq_refl).
exact(payment_mark_body call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v
(fun b len O=>or_introl(Base b len O)) M (conj Group(proj2 Reg)) KR Execute (caller_table_links_frame s call eq_refl Links)).
Qed.
End Qz34d7.

Module Qz34d8.
Import Qza0 Qz1a0 Qz200 Qz3437 Qz34bf Qz3342 Qz819 Qz257 Qzc8c Qz13fa Qz1197 Qzd6c.
Import HostMemory.
Import Qz45f.
Import Qz34c2 Qz34c6 Qz34c7 Qz265b Qza01 Qz1eda Qz12c Qz34c8 Qz1a70 Qz18d2 Qz2448.
Import Qz3206.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd80 Qzd77 Qzd Qzb Qz190f Qz2d98 Qzd7d Qz45e Qz26 Qz1e Qz2ef Qz7ca Qz81c Qzd78 Qz1d0 Qz3208 Qz3209 Qz1a8b Qz34ca Qz190a Qz2db6 Qz18bb Qz18d5 Qz2db8 Qz2d99 Qz1e3 Qzf Qz15 Qz190b Qz1ed3 Qz1ede Qz1847 Qz18b3.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Opaque evaluate guest_table guestAst.

Import Qz34bc Qz34d5 Qzf20 Qz240d Qz2360 Qz22cc Qz95b Qz13fc.
Local Abbreviation increment:=(function_body guestFn_increment_nonce).

Import Qz241f Qz2431 Qzd6e Qzd77 Qz1d8 Qz2eff Qz2efe Qz2f12 Qz2f0a Qz45e Qz200 Qz95b Qz2ef Qz7ca Qz1d0 Qz130e Qz31da Qz31e9 Qz31cf Qz30e6 Qz1e3 Qzf Qz15 Qza01.
Import Qz9a8 Qzd80 Qz2c1 Qz22cc Qz1a70 Qz2417 Qz1a72 Qz12c Qzd Qzb Qz1e Qza0 Qza1 Qz18d2 Qze66 Qz819 Qz1197 Qza12 Qz848 Qz1a0 Qzd7b Qz89e Qze32 Qzc7 Qz9b.
Import Qz3437 ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep Qzd6c Qzf20.
Local Opaque evaluate guestAst guest_table.

Import Qz3438 Qz34d6 Qz33e2 Qz34d7 Qz2d91 Qz1904 Qz1857.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem registered_creation_prelude bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (sel:word 64->N->Prop) m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->
under_output start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n log ->(forall b len,sel b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
Q s ->Q z.
Proof.
intros D start builder base U P Nib Sponge Bl Arr (out & Init & Path) Rd DRun Cut M T J Geo Gap Sub Room Cover Cm Cell K Kind Sp Pre Q (Reg & Covered).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof Geo as(BL & LB & BA & AT & AF).
split.
- destruct(prelude_trace_run s z m ca (proj1 M) Cm Kind Cell Pre)as
(a & b & c & v & e & f & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & (Et & Arg & r & Inc) & F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd (proj1 journal_globals_fixed));exact J. }
destruct(prelude_frame_tables s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(child_indexed_destroy input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del)
as(Tb & Kb & Step & High & DelKeep).
destruct(prelude_frame_tables b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & MarkKeep).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(prelude_frame_tables v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re (proj1 journal_globals_fixed))Jd).

assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd).
destruct(dispatch_table_bounds input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)
as(_ & Buf & _ & _ & Cap).
pose proof(@transient_frame HostMemory.HostMemory bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns)as Frame.
pose proof(Frame s a A Reg)as Ga.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra DRun Del)as TimeA.
pose proof(payment_destroy_storage a b lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret
Ma Cover Room (conj Ja Cap) Geo Buf ltac:(lia) (proj1 Ga) Del ltac:(lia) (proj2 Ga))as Gb.
pose proof(Frame b c B Gb)as Gc.
assert(Key:deployable_key_region c bs tx msg fence first owns).
{ destruct Kc as(Al & _ & X & RX & Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations c bs tx msg fence first owns X (proj1(proj1 Gc)) RX)as Both.
exists ca,X;exact(conj Addr(conj Both(created_address_owned c bs tx msg fence first ca wide Both (or_intror Address) Al))). }
pose proof(proj1(proj2(created_mark_registered c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv
Cover Mc (proj1 Gc) Key Mark)))as Rv.
pose proof(payment_mark_body c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv
Cover Mc (proj1 Gc) Key Mark (proj2 Gc))as Lv.
pose proof(Frame v e E (conj Rv Lv))as Ge.
destruct(dispatch_table_bounds input ctxt s0 k d _ e bs pl rows n bo arr tx log builder msg fence first D Root Re(proj1 Te)Je)
as(_ & _ & _ & _ & CapE).
apply(Frame f z F).
exact(registered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns e f r ca
D U P Nib Sponge Bl Arr ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path Re)))
(reached_trans _ _ _ _ _ _ Root Re) Room Cover Arg (or_intror Ke) (conj Je CapE) Geo ltac:(lia)
(proj1 Ge) Inc ltac:(lia) (proj2 Ge)).
- destruct(evaluate_invariants _ _ _ _ Pre)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel s z M Covered _ Dom Byte _ _ _).
+ intros h H.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(resuming_marked_heap_floor child_prelude s z (w2n hp) _ (proj1 M)
eq_refl eq_refl eq_refl (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Pre Logic.I)as(top & Pt & Span).
exists top;exact(conj Pt(proj1 Span)).
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (child_prelude,s)(proj1 M) _ _ _ Pre);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (child_prelude,s)(proj1 M) _ _ _ Pre);vm_compute;reflexivity.
+ intros b len Own High End watch W.
pose proof(proj1(proj1 Reg))as(_ & _ & _ & _ & _ & _ & _ & _ & TxFence & FenceMsg & _).
refine(history_creation_prelude owns b len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z
D U P Root Rd DRun Cut M T J ltac:(lia) Cm Cell K Kind Sp Pre (proj1(proj1 Reg)) (Sub b len Own) W _ _ _ _);
unfold contained_word in W;lia.
Qed.
End Qz34d8.

Module Qz34d9.
Import Qz45e Qz1a0.
Import Qzd80 Qzd7d.
Import Qz34d8 Qz34bf Qz3302 Qz34bc Qz190f Qz3206 Qz1847 Qz18d2 Qzf20.
Import Qz3169 Qz31d4.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22cc Qz241f Qz2439 Qz29c2 Qzd6e Qzd77 Qz12c Qz2d4 Qzb Qz2efe Qz2f12 Qz2f14 Qz1f43 Qz200 Qz96 Qz136 Qz26 Qzd6c Qz1f44 Qz2ef2 Qz1e Qz2ff3 Qz2ef Qz7ca Qzf70 Qz1d0 Qz130e Qza0 Qz30b1 Qz30b2 Qz30b3 Qz31e1 Qz30af Qz32aa Qz2ff4 Qz31cf Qz2fa6 Qz30e6 Qz31ca Qz1e3 Qzf Qz1d85 Qz15 Qzf05 Qza01 Qzaf.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma registered_creation_throw sel ws kb input ctxt s0 k lower (a u w last e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ex cell dir floor packet stop owns (chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->
under_output start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
Q w ->Q last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo Gap Sub Room Cover
((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous) Launch Run Q (Reg & Covered).
destruct Under as(out & Init & Route).
pose proof(reached_trans _ _ _ _ _ _ Init Route)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(launch_tables_at_live w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:indexed_start_for w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(indexed_exception_for msg w last ex(proj1 Mw)Seed Run)as(s & z & (_ & Kind & Name) & At & Frame & Pre & Data).
destruct(prelude_frame_tables w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts & Ks).
assert(Cms:has_word s(strlit "cm")m)by(unfold has_word;rewrite Name;exact Cm).
assert(CellS:gas_cell s m 32=panSem.Word ca)by(unfold gas_cell;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dl & _ & ByteLast & _).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz & _ & B & _).
assert(Dom:memaddrs last=memaddrs z)by(now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w)).
assert(Byte:be last=be z)by(now rewrite ByteLast,B,(f_equal be Frame:be s=be w)).
assert(Older:forall a,w2n a+8<=scratchStart ->memory last a=memory z a).
{ intros;now rewrite(f_equal fst Data:memory last=memory z). }
assert(Qs:Q s)by exact(conj(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg)
(covered_same _ _ _ _ w s Frame Covered)).
pose proof(registered_creation_prelude bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z
D U P Nib Sponge Bl Arr (ex_intro _ out(conj Init Route)) Path Body Cut Ms Ts Js Geo Gap Sub Room Cover Cms CellS Ks Kind Sps Pre Qs)as Qz.
refine(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room z last (mapped_preserved _ _ _ _ Pre Ms) Dom Byte _ Older Qz).
intros name _;now rewrite(f_equal snd Data:globals last=globals z).
Qed.
End TrackCache.
End Qz34d9.

Module Qz34da.
Import Qz34bc Qz34bf Qz3302 Qz2ef.
Import Qz31d4 Qz3169.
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
Import Qz1cd1 Qzd Qz257 Qz2e8 Qz361 Qz37d Qz96 Qz2d0 Qz136 Qzd9f Qzd6c Qz377 Qz483 Qz1e Qz375 Qz1d0 Qza0 Qz31cf Qz30e6 Qz31ca Qz31d6 Qz13fd Qzf Qz1b32 Qz1b3b Qz374 Qz1a0.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Start.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Step:=(quiet_registration bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Lemma same_step (x y:S):state_frame y=state_frame x ->Step x ->Step y.
Proof.
intros Eq (G & Reads);split.
- exact(transient_frame bs pl rows n bo arr tx log buf cell dir lo msg fence first packet stop owns x y Eq G).
- exact(covered_same _ _ _ _ x y Eq Reads).
Qed.
Lemma registered_paid_start (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Step z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(frame_start_bound_result _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(same_step z before S0 (Keep en z _ Site Entry B Logic.I)).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S0.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(exception_catalog_footprint st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys & Words).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].

destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
apply(same_step u before Res).
exact(quiet_older bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room st u Mst D Byte Keys
(fun a Bound=>Words a ltac:(lia)) (same_step z st Hst (Keep en z _ Site Entry B eq_refl))). }
destruct Pre as(R & Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(same_step last t End).
refine(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room before last
_ (conj G(conj D(conj Byte Low))) Prev).
change(mapped(state_frame before)).
destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- rewrite S0;exact(mapped_preserved _ _ _ _ B Men).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
rewrite Res;apply(mapped_preserved _ _ _ _ Hand).
change(mapped(state_frame handler));rewrite S0;exact(mapped_preserved _ _ _ _ B Men).
Qed.
End Start.
End Qz34da.

Module Qz34db.
Import Qz13fc Qz14fd.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3342.
Import Qz1ce7 Qz34bf Qzd77 Qzd80 Qz170b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem registered_world_interval (s t:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first (owns:word 64->N->Prop) packet bytes hp top sel:
mapped s ->(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n bs<=w2n arr+128 ->heap_ptr_at s hp ->
quiet_registration bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
quiet_registration bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel t.
Proof.
intros M Sub Floor Ptr0 (((Runtime & Cat) & Links) & C0) End Al Grow Keys Dom Byte Mem.
destruct Runtime as(h0 & old & fresh & warm & Layout).
pose proof(heap_fold s hp h0 Ptr0 (proj1 Layout))as ->.
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in Layout.
assert(Lay:runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm).
{ destruct Layout as(P & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(Sub b k O))]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(Sub b k O)P0)]. }
assert(Keep:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a (lookup_layout_above_block s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)
(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
assert(Low:forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a).
{ pose proof Layout as(_ & _ & _ & _ & TF & FM & Top & FH & _);intros;apply Mem;lia. }
pose proof C0 as(h & parts & records & zones & ix & Ptr & Frozen & Span).
pose proof Layout as(H & _ & _ & _ & Fit & _ & _ & _ & Bs & Ts & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split;[split;[split|]|].
- refine(keep_lookup_rows s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
- refine(frozen_cold_catalog s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm
(w2n tx) parts records zones ix M Cat Layout Cold End (proj1 Grow) (Keys _ _) (Keys _ _) Dom Byte Frozen _).
* cbn;tauto.
* cbn;tauto.
* intros b len P a C;pose proof(Span b len P)as(_ & L & Hi).
unfold contained_word in C;apply Low;lia.
- exact(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns Layout Cold End (proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts) Dom Byte Links).
- refine(covered_band dir tx (w2n arr+128) sel s t M C0 _ Dom Byte (Keys _ _) (Keys _ _) _).
+ intros h0 P0;unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-;exists top;exact(conj End(proj1 Grow)).
+ cbn;tauto.
+ cbn;tauto.
+ intros base len Own High Hi watch Cell;apply Low;unfold contained_word in Cell;lia.
Qed.
End Qz34db.

Module Qz34dc.
Import Qz34db Qz34bf Qz1cd1 Qz13fa Qz13fc Qz18bb Qzd80.
Import Qz31d4 Qz3169.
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
Import Qz23ba Qz2403 Qz2629 Qz23fd Qz261a Qzd77 Qz309 Qz257 Qz125c Qz45f Qz12dc Qz45e Qz136 Qzd9f Qz26 Qz30a Qzd6c Qz465 Qz1e Qz78f Qz1b7c Qz375 Qz1dd Qz30f Qz1d0 Qz489 Qz30e6 Qz31d6 Qz1e3 Qzf Qz1197 Qz15 Qzda0.
Import Qz31d4 Qz3169.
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
Import Qz23ba Qz2200 Qz2202 Qz2629 Qz23fe Qz23fd Qz2400 Qzd77 Qze14 Qzd Qz257 Qz125c Qz12dc Qz13c3 Qz96 Qz136 Qz13c4 Qzd9f Qz26 Qzd6c Qz483 Qz1e Qz2ef Qz95a Qz1b4a Qz786 Qz375 Qz1ba5 Qz1dd Qz30f Qz1d0 Qz489 Qza1 Qz30e6 Qz31ca Qz31d6 Qz1c5e Qz1e3 Qzf Qz1197 Qz15 Qzda0.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Section Effects.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Lemma registered_emit input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
Reg x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Reg y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Below.
refine(emitter_older_word input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Below _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap)) _)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
refine(registered_world_interval x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp top sel Mx Sub Low Ptr Init Stop Align Span _ Dom Byte Keep).
- intros name [<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)
by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (function_body guestFn_emit_transfer_log,x) (proj1 Mx) Em _ _ Run));apply All;cbn;tauto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_emit_transfer_log,x) (proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_emit_transfer_log,x) (proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
Qed.
Lemma registered_dispatch input ctxt s0 k (p:S) child ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start prologue p ->active_child p child ->frame_record child ->
w2n sponge_frontier<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Reg site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Front Le World site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz125c.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(stop & End & Span).
assert(SB:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

assert(W:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) prologue p _ _ Cp eq_refl Visit));exact World. }
refine(registered_world_interval x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp stop sel (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) At) Sub Low Ptr Init End Align Span _ Dom Byte _).
2:{ intros a Above Below;exact(world_dispatch_word input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim ltac:(lia) Below Run Flow). }
- intros name [<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)
by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B _ _ Run));apply All;cbn;tauto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (precompile_dispatch,en) C _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (precompile_dispatch,en) C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Effects.
End Qz34dc.

Module Qz34dd.
Import Qz31d4 Qz3169.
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
Import alignment.
Import Parameters.
Import Qzf76 Qz21e0 Qz1d88 Qz233d Qz21e2 Qz12c Qzd Qz362 Qz13e3 Qz1b30 Qz45e Qz200 Qz96 Qz136 Qz2da Qz36a Qz490 Qzfc5 Qzd6c Qz483 Qz1c07 Qz487 Qz1f40 Qz1e Qz986 Qz13b8 Qz2ef Qz7ca Qz1928 Qz30f Qz1d0 Qz489 Qza0 Qza1 Qz31cf Qz3295 Qz30e6 Qz31ca Qz279 Qzf Qz15 Qz11ad Qz1b2b Qz1a0 Qzaf Qz9b Qzb4.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz3296 Qz1d8a.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

(* Plain setup steps expose only memory and globals. Retain the last
   mapped writer exit until we need to transport the registration. *)
Section Registered.
Context (cacheTag:storage_pin)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context (G:S->Prop)(Keep:forall x y,mapped x ->operand_heap x y ->G x ->G y).
Local Abbreviation Q:=(bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x /\above_active_frame h x ev).
Definition delayed_registration (x:S):=exists y,mapped y /\operand_heap y x /\G y.

Lemma delay_here x:mapped x ->G x ->delayed_registration x.
Proof. intros M H;exists x;refine(conj M(conj _ H));repeat split;reflexivity. Qed.

Lemma delay_force x:delayed_registration x ->G x.
Proof. intros(y & M & O & H);exact(Keep y x M O H). Qed.

Lemma delay_move x z:operand_heap x z ->delayed_registration x ->delayed_registration z.
Proof.
intros(A & B & C & D)(y & M & (E & F & J & W) & H).
exists y;refine(conj M(conj _ H)).
split;[now rewrite A|split;[now rewrite B|split;[now rewrite C|]]].
intros q L;now rewrite D,W.
Qed.

Lemma registered_quiet_prefix f0 pre r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13e3.executing_stack_state h ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer h ev ->guest_arenas h ->Layout h ->G h ->
(forall site f args,member_name setup_writers f=true ->calls_here site f args ->
forall x p ls rt rv z,reached(started_prefix(function_body f0))h site x ->Q x ->G x ->
Qz1d0.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->
finish_or_error rv ->Q z /\G z) ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(setup_log_site h ev rec 88 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 88)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Tracked:=fun x=>Extra x /\delayed_registration x).
assert(Move:forall x y,setup_plain x y ev ->Tracked x ->Tracked y).
{ intros x y (Heap & _ & Above) ((L & High) & Snap);split.
- split;[exact(pinned_operand cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(delay_move x y Heap Snap). }
assert(Inv:((copy_watch h pre bs tx msg fence first ev rec a /\Tracked pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\
record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit (((Watch & Ext & Snap) & BG) & Rec) Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit (conj(conj(conj Watch Ext)BG)Rec) (delay_force _ Snap) Enter Body Good)
as((((Wz & ExtZ) & BGz) & RecZ) & Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(delay_here z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(delay_here h M Init)]. }
destruct Inv as((((_ & Stack & _ & Word) & (L & High) & Snap) & BG) & Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj (delay_force _ Snap) Word))).
intros q [[(i & I & ->)|Up] _];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End Qz34dd.

Module Qz34de.
Import Qz34dc Qz34dd Qz1d8a.
Import Qz34db Qz34bf Qz1cd1 Qz13fa Qz13fc Qz18bb Qzd80.
Import Qz31d4 Qz3169.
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
Import Qz23ba Qz2403 Qz2629 Qz23fd Qz261a Qzd77 Qz309 Qz257 Qz125c Qz45f Qz12dc Qz45e Qz136 Qzd9f Qz26 Qz30a Qzd6c Qz465 Qz1e Qz78f Qz1b7c Qz375 Qz1dd Qz30f Qz1d0 Qz489 Qz30e6 Qz31d6 Qz1e3 Qzf Qz1197 Qz15 Qzda0.
Import Qz31d4 Qz3169.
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
Import Qz23ba Qz2200 Qz2202 Qz2629 Qz23fe Qz23fd Qz2400 Qzd77 Qze14 Qzd Qz257 Qz125c Qz12dc Qz13c3 Qz96 Qz136 Qz13c4 Qzd9f Qz26 Qzd6c Qz483 Qz1e Qz2ef Qz95a Qz1b4a Qz786 Qz375 Qz1ba5 Qz1dd Qz30f Qz1d0 Qz489 Qza1 Qz30e6 Qz31ca Qz31d6 Qz1c5e Qz1e3 Qzf Qz1197 Qz15 Qzda0.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Section Effects.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma registered_paid_prologue input ctxt s0 k (p z:S) child floor lower r ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
w2n sponge_frontier<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->
Reg p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz1d0.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Reg t) ->
Reg z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Front Le World Init Run Flow Time Move.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:checked_effects prologue_mutates prologue=true)by(vm_compute;reflexivity).
set(Tracked:=delayed_registration Reg).
assert(Data:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(delay_move Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(delay_force Reg (quiet_operand_keep bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room))as Force.
refine(Force z (checked_effects_sound prologue p Tracked Data prologue_mutates _ Mp _ Check p r z (reached_root _ _)(delay_here Reg p Mp Init) Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(delay_here Reg y (mapped_preserved _ _ _ _ Body Mx) _).
destruct(mutates_names f Name)as[->|[->| ->]].
- exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(registered_dispatch bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low
input ctxt s0 k p child ws D Root Ev Fr Front Le World site args Here x b ls rt v y At (Force x Prev) Enter Body Good).
- assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ (proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args b ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz125c.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

exact(registered_emit bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low
input ctxt s0 k (set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F
(Force (set_locals ls(dec_clock x)) (Data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev)) Body).
Qed.
End Effects.
End Qz34de.

Module Qz34df.
Import Qz34c2 Qz34c6 Qz34c7 Qz265b Qza01 Qz1eda Qz12c Qz34c8 Qz1a70 Qz18d2 Qz2448.
Import Qz3206.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd80 Qzd77 Qzd Qzb Qz190f Qz2d98 Qzd7d Qz45e Qz26 Qz1e Qz2ef Qz7ca Qz81c Qzd78 Qz1d0 Qz3208 Qz3209 Qz1a8b Qz34ca Qz190a Qz2db6 Qz18bb Qz18d5 Qz2db8 Qz2d99 Qz1e3 Qzf Qz15 Qz190b Qz1ed3 Qz1ede Qz1847 Qz18b3.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Opaque evaluate guest_table guestAst.

Theorem destruct_move_support input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start move en ->reached Qz15.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->(owned_query 20 owns sender \/separated_block_account_key bs sender) ->(owned_query 20 owns recipient \/separated_block_account_key bs recipient) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo GapKey Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(transfer_table_bindings_at_reached en u move b (or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->creation_journal_names u log).
{ intros b u At;destruct Names as(A & B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
refine((fun result=>conj(proj1 result)(proj1(proj2 result)))
(registered_transfer_with_invariant en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ (fun _=>False)
caller_table_links lower ret _ Me Links Init
(Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun _ E=>False_rect _ E) _ Run Cut)).
- intros x z h top _ R Frame Upper W.
exact(payment_runtime_frame x z bs tx msg fence first owns h top (proj1 R) Frame W).
- intros b u v value [->| ->] At Body Time Reg Held.
+ assert(O:under_output start getter u).
{ destruct Origin as(o & V & Earlier);exists o;exact(conj V(reached_trans _ _ _ _ _ _ Earlier At)). }
assert(Key:exists key,has_word u(strlit "addr")key /\(owned_query 20 owns key \/separated_block_account_key bs key)).
{ destruct(transfer_getter_address en u sender recipient (proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
assert(End:reg v /\caller_table_links v).
{ destruct Operand as[Query|Sep].
- exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value
D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub (ex_intro _ key(conj Addr Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) u lower bs tx msg fence first owns key (path_mapped _ _ _ _ M To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Addr Query) Reg Held).
- refine(linked_getter_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub Addr _ Reg Held).
intros call dst Rc Lc Slot.
exact(separated_account_query call bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first dst key
(runtime_subset call bs tx msg fence first _ owns Rc (fun p len H=>Sub p len(or_introl H))) Lc GapKey Slot Sep). }
exact(conj(proj1 End)(conj(proj2 End)(fun _ E=>False_rect _ E))).
+ assert(Key:exists key,has_word u(strlit "addr")key /\(owned_query 20 owns key \/separated_block_account_key bs key)).
{ destruct(transfer_commit_reads_its_address en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
destruct(destruct_account_commit input ctxt s0 k u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
D (reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At) Addr Operand Sub Room (J _ u At) Geo Reg Body Time Held)as(End & L).
exact(conj End(conj L(fun _ E=>False_rect _ E))).
Qed.

Lemma transfer_sender_registration input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start move en ->reached Qz15.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->readable_key bs tx msg fence first en sender ->(owned_query 20 owns recipient \/separated_block_account_key bs recipient) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QS as[Sep|(Al & Low & X & RX & Address)].
- exact(destruct_move_support input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient (or_intror Sep) QR Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X (proj1 Init) RX)as Both.
pose proof(created_address_owned en bs tx msg fence first sender wide Both (or_intror Address) Al)as Query.
assert(Other:owned_query 20 wide recipient \/separated_block_account_key bs recipient).
{ destruct QR as[(Fit & Read)|Sep];[left|now right].
split;[exact Fit|intros a W;destruct(Read a W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct(destruct_move_support input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room (fun p len H=>or_introl(Sub p len H)) Sender Recipient (or_introl Query) Other Names Geo Gap
(conj Both(proj2 Init)) Run Cut Links)as((Tables & Cat) & L).
exact(conj(conj(runtime_table_restriction t bs tx msg fence first wide owns (fun p len H=>or_introl H) Tables)Cat)L).
Qed.

Theorem paid_move_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start move en ->reached Qz15.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->readable_key bs tx msg fence first en sender ->readable_key bs tx msg fence first en recipient ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QR as[Sep|(Al & Low & X & RX & Address)].
- exact(transfer_sender_registration input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS (or_intror Sep) Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X (proj1 Init) RX)as Both.
pose proof(created_address_owned en bs tx msg fence first recipient wide Both (or_intror Address) Al)as Query.
destruct(transfer_sender_registration input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room (fun p len H=>or_introl(Sub p len H)) Sender Recipient QS (or_introl Query) Names Geo Gap
(conj Both(proj2 Init)) Run Cut Links)as((Tables & Cat) & L).
exact(conj(conj(runtime_table_restriction t bs tx msg fence first wide owns (fun p len H=>or_introl H) Tables)Cat)L).
Qed.

Theorem destruct_move_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
under_output start move en ->reached Qz15.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->reg t /\caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
exact(paid_move_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS (or_introl QR) Names Geo Gap Init Run Cut Links).
Qed.
End Qz34df.

Module Qz34e0.
Import Qz34df Qz3418 Qz2452 Qz1d8a.
Import Qz45e Qz1ccd.
Import Qz1ccf Qz34d5 Qz33e9 Qza01 Qz22cc.
Import Qz34c6 Qz34cf Qz34b8 Qz34bc Qz190f Qz18bb Qz18b3 Qz3206 Qzd7d Qzd80 Qz1847.
Import Qz34d0 Qz34d2 Qz34bf Qz3427 Qz33ed Qz3342 Qz3302 Qz31cd Qz2ef7 Qz200 Qz490 Qz1a0 Qz30e6 Qz819 Qz257 Qz13fa Qz13fc Qzc8c Qzf20 Qza12.
Import Qz31df Qz3169.
Import asm.
Import Qz3169 Qz31d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e81 Qz1f62 Qz22cc Qz2585 Qz1f63 Qz1a70 Qz228d Qz1518 Qzd6e Qzd77 Qz12c Qzd Qz257 Qz45f Qz12dc Qz200 Qz136 Qze0d Qz342 Qzd9f Qz26 Qz9af Qz1eda Qzd6c Qzd1b Qzd02 Qz9b0 Qz483 Qz1e Qz95b Qze13 Qz2ef Qz7ca Qz36b Qz9fa Qz95a Qz375 Qz1ee3 Qz1dd Qz30f Qz1dcb Qz1d0 Qz130e Qz30e6 Qz31ca Qz327b Qz1e3 Qzf20 Qzf Qz819 Qz1197 Qz15 Qza01 Qz84f.
Import Qz2586 Qz2587.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.



Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem registered_paid_switch buf cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop) input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor anchor fence first packet (w2n stop-w2n packet) owns sel in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start prologue en ->
under_output start prologue en ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n anchor+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz1d0.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
Step t.
Proof.
intros builder Step D start U P Pro (out & Out & Origin) Nib Sp Pl Bounds Room Cover Sub Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1dcb.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f62.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop0 & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.Qz1f63.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(quiet_call_finishes_as_return s t (strlit "move_ether") args move ls rt outcome (proj1 Ms)
ltac:(vm_compute;reflexivity) Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(transfer_data en m block tx anchor fence first Same Dom (reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
pose proof(readable_key_keep en m block tx anchor fence first sender Preserve SR)as Sy.
pose proof(readable_key_keep en m block tx anchor fence first recipient Preserve RR)as Ry.
pose proof Bounds as(_ & JB & BA & AT & AF).
assert(Gm:Step m).
{ refine(quiet_operand_keep block pl rows n bo arr tx j buf cell dir floor anchor fence first packet (w2n stop-w2n packet) owns sel
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room en m Me _ Old).
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Gm as(Reg & Covered).
assert(Jm:FLOOKUP(globals m)(strlit "journal")=Some(ValWord j))by now rewrite G.
assert(Cm:FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by now rewrite G.
split.
- exact(paid_move_registered input ctxt s0 k lower block pl rows n bo arr tx j buf cell dir floor anchor fence first packet stop owns m t v sender recipient
D U P Nib Sp Pl ltac:(lia) ltac:(lia) (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ Origin Move))) At Room Cover Sender Recipient Sy Ry (conj Jm Cm) Bounds ltac:(lia) (proj1 Reg) Run Time (proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT & _ & ByteT & _).
refine(covered_band dir tx (w2n arr+128) sel m t Ms Covered _ DomT ByteT _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Hptr & _ & Max & _).
unfold heap_ptr_at in Hptr,H0;rewrite Hptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_move_ether) m t (w2n hp) _ (proj1 Ms)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp & Hnew & Span).
exists newhp;exact(conj Hnew(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_move_ether,m)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_move_ether,m)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
* intros base len Own High End watch Cell.
pose proof(history_transfer_word owns base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient
D At (proj1(proj1 Reg)) (Sub base len Own) Cell ltac:(lia) ltac:(lia) ltac:(unfold contained_word in Cell;lia)
Initial U P Run Time ltac:(lia) Sender Recipient Sy Ry Order ltac:(now rewrite G) Before BeforeTx Jm Cm)as(_ & _ & Keep).
exact Keep.
Qed.
End Qz34e0.

Module Qz34e1.
Import Qz34dd Qz233e Qz2272 Qz1cbe Qz24e.
Import Qz31d4 Qz3169.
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
Import alignment.
Import Parameters.
Import Qzf76 Qz21e0 Qz1d88 Qz233d Qz21e2 Qz12c Qzd Qz362 Qz13e3 Qz1b30 Qz45e Qz200 Qz96 Qz136 Qz2da Qz36a Qz490 Qzfc5 Qzd6c Qz483 Qz1c07 Qz487 Qz1f40 Qz1e Qz986 Qz13b8 Qz2ef Qz7ca Qz1928 Qz30f Qz1d0 Qz489 Qza0 Qza1 Qz31cf Qz3295 Qz30e6 Qz31ca Qz279 Qzf Qz15 Qz11ad Qz1b2b Qz1a0 Qzaf Qz9b Qzb4.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz3296 Qz1d8a.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

(* Plain setup steps expose only memory and globals. Retain the last
   mapped writer exit until we need to transport the registration. *)
Section Registered.
Context (cacheTag:storage_pin)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context (G:S->Prop)(Keep:forall x y,mapped x ->operand_heap x y ->G x ->G y).
Local Abbreviation Q:=(bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x /\above_active_frame h x ev).
Lemma registered_paid_prefix f0 pre r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13e3.executing_stack_state h ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer h ev ->guest_arenas h ->Layout h ->G h ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->Qz2272.sender_site site=true) ->
forall x p ls rt rv z,reached(before_mark funds_mark(function_body f0))h site x ->Q x ->G x ->
Qz1d0.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->
finish_or_error rv ->Q z /\G z) ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(setup_log_site h ev rec 88 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 88)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Tracked:=fun x=>Extra x /\delayed_registration G x).
assert(Move:forall x y,setup_plain x y ev ->Tracked x ->Tracked y).
{ intros x y (Heap & _ & Above) ((L & High) & Snap);split.
- split;[exact(pinned_operand cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(delay_move G x y Heap Snap). }
assert(Inv:((copy_watch h pre bs tx msg fence first ev rec a /\Tracked pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\
record_words h pre rec).
{ refine(paid_record_watch h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit (((Watch & Ext & Snap) & BG) & Rec) Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit (conj(conj(conj Watch Ext)BG)Rec) (delay_force G Keep _ Snap) Enter Body Good)
as((((Wz & ExtZ) & BGz) & RecZ) & Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(delay_here G z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(delay_here G h M Init)]. }
destruct Inv as((((_ & Stack & _ & Word) & (L & High) & Snap) & BG) & Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj (delay_force G Keep _ Snap) Word))).
intros q [[(i & I & ->)|Up] _];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End Qz34e1.

Module Qz34e2.
Import Qz34e1 Qz2272 Qz24e Qz1cbe Qz2f4f Qz2380 Qz248.
Import Qz3169.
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
Import alignment.
Import Parameters.
Import Qzd Qz157f Qz1b30 Qz45e Qz200 Qz2da Qz36a Qz490 Qzfc5 Qzd6c Qz483 Qz1e Qz95b Qz986 Qz13b8 Qz2ef Qz7ca Qz1928 Qz30f Qz1d0 Qza0 Qz3298 Qz3296 Qz30e6 Qz279 Qz1e3 Qz15 Qz1a0 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz34dd Qz34bf Qz487 Qz13e3 Qz1f40 Qz136 Qzf Qz12c.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma registered_paid_sites (start s h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
cell dir floor packet bytes owns sel lower:
let f0:=opcode_decl op in
reached Qz15.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
mapped start ->lower<=clock t ->(op=241 \/op=242) ->
evaluate(function_body f0,h)=(r,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state h ev rec ->
placed_frame_buffer h ev ->guest_arenas h ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let Q:=bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
(f=strlit "get_account" ->Qz2272.sender_site site=true) ->
reached(before_mark funds_mark(function_body f0))h site x ->calls_here site f args ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
Q x ->G x ->Qz1d0.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->Q z /\G z) ->
forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(registered_paid_prefix cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G
(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)
f0 pre result ltac:(tauto) (path_mapped _ _ _ _ Ms Hit) Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here Sender x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ (reached_root (function_body f0) h) Visit Here)as(site' & Path & Call).
assert(At:reached(function_body f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }

destruct(classic(f=strlit "extend_memory"))as[->|Ne].
-
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(registered_quiet_expand bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv
(proj1 M) (reached_trans _ _ _ _ _ _ Site LocalSite) Call
(path_mapped _ _ _ _ Ms LocalSite) Fr Gap Enter Body Good Before After Ix)as(B & Fwd);exact(conj B(Fwd Reg)).
- pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
assert(Wm:member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 Mh)cc_no_alive Visit)as No.
subst f;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
assert(Options:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Wm as[W|W];[apply member_name_in in W;cbn[setup_writers List.map List.In]in W;clear -W Ne;intuition congruence|tauto]. }
exact(Wr site f args x p ls rt rv z Options Sender Visit Here (reached_trans _ _ _ _ _ _ Hit At)
Ix Reg Enter Body Good (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End Qz34e2.

Module Qz34e3.
Import Qz3169.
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
Import alignment.
Import Parameters.
Import Qzd Qz157f Qz1b30 Qz45e Qz200 Qz2da Qz36a Qz490 Qzfc5 Qzd6c Qz483 Qz1e Qz95b Qz986 Qz13b8 Qz2ef Qz7ca Qz1928 Qz30f Qz1d0 Qza0 Qz3298 Qz3296 Qz30e6 Qz279 Qz1e3 Qz15 Qz1a0 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz34dd Qz34bf Qz487 Qz13e3 Qz1f40 Qz136 Qzf Qz12c.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma registered_quiet_sites (start s h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
cell dir floor packet bytes owns sel lower:
let f0:=opcode_decl op in
reached Qz15.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
mapped start ->lower<=clock t ->(op=244 \/op=250) ->
evaluate(function_body f0,h)=(r,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state h ev rec ->
placed_frame_buffer h ev ->guest_arenas h ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let Q:=bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
reached(started_prefix(function_body f0))h site x ->calls_here site f args ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
Q x ->G x ->Qz1d0.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->Q z /\G z) ->
forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(registered_quiet_prefix cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G
(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)
f0 pre result Kind (path_mapped _ _ _ _ Ms Hit) Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ (reached_root (function_body f0) h) Visit Here)as(site' & Path & Call).
assert(At:reached(function_body f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply member_name_in in Name;cbn[setup_writers List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
-
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(registered_quiet_expand bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv
(proj1 M) (reached_trans _ _ _ _ _ _ Site LocalSite) Call
(path_mapped _ _ _ _ Ms LocalSite) Fr Gap Enter Body Good Before After Ix)as(B & Fwd);exact(conj B(Fwd Reg)).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence) Visit Here (reached_trans _ _ _ _ _ _ Hit At)
Ix Reg Enter Body Good (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End Qz34e3.

Module Qz34e4.
Import Qzd77 Qz170b Qzf11 Qza0f.
Import Qz1a0.
Import Qz3342.
Import Qz341a Qz34ba Qz338d Qz3302 Qz34bc Qz18bb Qz18b3 Qz1f3f Qzf0e Qz1f46 Qz20ed Qz224c Qz1aef Qz13fa Qz257 Qz13fc Qzd7d Qz136.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2093 Qzf1f Qz12c Qzd Qzf81 Qzb Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qzda6 Qz200 Qz96 Qz136 Qzd9f Qz483 Qz1f46 Qzf57 Qz1e Qz986 Qz2091 Qz2ef Qz36b Qz30f Qz1d0 Qza0 Qzf0f Qz279 Qzd81 Qz1a87 Qzf Qz819 Qza12 Qzf85 Qz1e2 Qz2092 Qz260f Qz209b Qz1ae9 Qzaf.
Import Qz29cd Qz226a Qz33ed Qzf20 Qz1a70 Qz9b Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.


Import alignment.
Import Qz23bd Qz34b9 Qz1f32 Qz34bf Qz3426 Qzd81 Qze32 Qz1abe Qz1c13 Qzd80 Qz819 Qz18d2.
Import lemmas.
Section Warm.
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation G:=(quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Lemma quiet_warm_writer (x z:S) ev rec args p ls rt r:
let builder:=BuilderKeyBuffer buf in
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len,sel b len ->owns b len) ->
mapped x ->frame_record ev ->
message_setup_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
setup_key (set_locals ls(dec_clock x)) ev ->
Qz1d0.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
G x ->G z.
Proof.
intros builder Bs Tx Fence Incl Mx Fr Px Rel0 Enter Run Flow ((Reg & Links0) & Rx).
destruct Rel0 as(addr & Key & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(warm_address_no_evm y z ex(proj1 Mx)Run). }
pose proof(message_setup_same x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct Py as(_ & _ & (Act & _) & _ & a & b & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).


assert(WQ:warm_query a hp addr).
{ destruct Rel as(h & P & K).
pose proof(heap_fold y hp h Hp P)as E;subst h.
destruct(warm_row_header y hp ev a b Rows')as(Tab & Ord & Cap).
rewrite Ord,Cap,Tab,w2n_n2w,N.mod_small in K.
- left;now rewrite Bytes.
- pose proof(proj1 Row)as(_ & _ & _ & _ & _ & _ & _ & End & _).
pose proof(w2n_lt hp);lia. }
pose proof(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl
(conj Reg(conj Links0(covered_incl x dir _ _ sel owns Incl Rx))))as Init.
destruct(warm_address_event y z ev a addr v Fr Mx Act S168 Key Run)
as[Same|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z Same Init)as(A & B & _).
exact(conj(conj A B)(covered_same _ _ _ _ x z Same Rx)).
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y entry Start Init)as(A & B & C).
assert(Me:mapped entry).
{ split;[exact(eq_trans(f_equal (@code 64 _) Start)(proj1 Mx))|exact(eq_trans(f_equal (@memaddrs 64 _) Start)(proj2 Mx))]. }
assert(Slot:gas_cell entry msg 152=Word(table_address a))by(rewrite <-S152;exact(f_equal(fun x=>gas_cell x msg 152)Start)).
assert(He:heap_ptr_at entry hp)by(unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Start:globals entry=globals y);exact Hp).
pose proof(truncate_row_data y entry hp a (f_equal (@memory 64 _) Start) (f_equal (@memaddrs 64 _) Start) (f_equal (@be 64 _) Start) Row)as Re.
pose proof(registered_warm_query entry fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns
a hp addr _ ret Bs Tx Fence Me A B C (or_introl Slot) Re He WQ T K V SetCall)as Post.
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns fin z End Post)as(Az & Bz & _).
refine(conj(conj Az Bz)_).
destruct(warm_query_owned entry fin bs tx msg fence first a hp addr _ ret owns Bs Tx Fence
Me (proj1 A) (or_introl Slot) Re He WQ T K V SetCall)as(_ & W & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel y z Mx (covered_same _ _ _ _ x y eq_refl Rx) _ Dom Byte _ _ _).
+ intros q H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(checked_success_heap_growth (function_body guestFn_warm_address) y z hp (Some(panSem.Return v))
ltac:(vm_compute;reflexivity) Mx Hp Al Lim Run Logic.I)as(top & Pt & _ & Grow & _).
exists top;auto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_warm_address,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_warm_address,y)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ intros q len O _ _ u Cell.
rewrite(f_equal (@memory 64 _) End:memory z=memory fin), (W q len u (Incl q len O) Cell).
exact(f_equal(fun t=>memory t u)Start).
Qed.
End Warm.
End Qz34e4.

Module Qz34e5.
Import Qz11ad.
Import Qz34e2.
Import Qz21dd Qz2380 Qz226d Qz2448 Qz1a70 Qz2272 Qzd77 Qz1cbe Qzf1f Qz12c Qzd Qz157f Qz248 Qz1b30 Qz45e Qz200 Qz96 Qz2da Qz11e8 Qz36a Qz24e Qz490 Qzfc5 Qzd6c Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qz2ef Qz2f27 Qz2f42 Qz2f4f Qz7ca Qz30f Qz1d0 Qz489 Qza0 Qza1 Qz3298 Qz3297 Qz32ae Qz328f Qz3296 Qz30e6 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qz209b Qz1ae9 Qzaf Qz9b.
Import Qz26 Qz329b Qz130e Qza01.
Import Qz34e3 Qz34bf Qz34e4 Qz329a Qz487.
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz2388 Qz238a Qz1a70 Qz226a Qz2269 Qzfa9 Qzd77 Qz2093 Qzf1f Qz12c Qzd Qzf81 Qz2f24 Qzfa6 Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qz1b30 Qz45e Qz200 Qz96 Qz136 Qz2da Qz11e8 Qz36a Qz490 Qzfc5 Qzd6c Qz2f40 Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qzf9d Qz2091 Qz2ef Qz7ca Qz1928 Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz3297 Qz3299 Qz3296 Qz30d2 Qz30d7 Qz30e6 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qzf85 Qz2092 Qz209b Qz2090 Qz1ae9 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_paid_reads input ctxt s0 k lower (s u h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz15.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->guest_arenas h ->guest_arenas s ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(funds_setup op)h site x ->calls_here site f args ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->G x ->Qz1d0.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
((f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first) ->
preserves_reservations x z bs tx msg fence first /\Layout z /\G z) ->
forall pre result,evaluate(funds_setup op,h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(paid_dispatch_read input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(registered_paid_sites cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower
Site Hit M (N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Run)) Op Run Before After Fr Gap
(executing_stack_data s h ev rec (f_equal (@memory_globals _)Eq) Ex) (buffer_data_transfer s h ev (f_equal (@memory_globals _)Eq) Buf) Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty Sender At Here Reach Ix Reg Enter Eval Good Lz.
pose proof Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(paid_bundle_warm_origin s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup & Key).
split.
2:{ exact(quiet_warm_writer bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv
Bs Tx Fence Incl (path_mapped _ _ _ _ Mh At) Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_ & _ & _ & _ & R).
exact(bundle_setup_warm cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At) Fr Gap Before After R Enter Eval Good Key Ix). }
assert(Wm:member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Ty as[->|[->|[->|[->|A]]]];try (left;vm_compute;reflexivity);tauto. }
assert(Ne:f<>strlit "extend_memory")by(clear -Ty;intuition congruence).
destruct Ix as((((R & St & Bank & Cell) & Old & High) & BG) & Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(paid_record_writers x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here
x p ls rt rv z At Bx Enter Eval Good)as(((Sz & _) & Bz) & Keep).
enough(Result:preserves_reservations x z bs tx msg fence first /\Layout z /\G z).
{ destruct Result as(Res & Next & Snap);split;[|exact Snap].
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold gas_cell;rewrite Keep;[exact(Record i I)|rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(regions_compose h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+ intros b c A B;unfold gas_cell in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+ rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr site f args x p ls rt rv z _ Sender At Here Reach Bx Old Reg Enter Eval Good Lz _).
- destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(handler_setup_writer f W Ne Nw).
- intro Kind.
refine(fixed_paid_handler_seed input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Qz34e5.

Module Qz34e6.
Import Qz848 Qz1e2.
Import Qz265b Qzf2c.
Import HostMemory.
Import Qz1a8f Qz96 Qz12c.
Import Qz9b Qz34c3 Qz34c5.
Import Qz3206.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18e8 Qzd80 Qzd77 Qzd Qzb Qz1904 Qzd7d Qz45e Qz26 Qz483 Qz1e Qz18ea Qz2ef Qz7ca Qz81c Qz30f Qz1d0 Qz1a8a Qz3207 Qz18fe Qz18bb Qz18d5 Qz1e3 Qzf20 Qzf Qz15 Qzdfe Qz1847 Qz18b3.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2d98 Qz2d99.
Import Qz34cd Qz34bc Qz1183 Qz1186 Qz1184 Qzd81 Qzdff Qz1a70 Qz1abb Qzea8 Qz9a8 Qz2c1 Qzd0f Qz9cc Qz89e Qza0 Qz95b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation tail:=(after_account_mark opt).
Import Qz34d3 Qz34d4 Qzafe Qz1d5 Qzc41 Qz2e9 Qz1cd0 Qza27 Qzb1 Qz45f Qz156d Qz1a8b Qz13fc.
Import extra.
Import finite_map.
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Theorem quiet_heap_getter input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->
heap_lookup_registration bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start lower.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room s t ret key (out & Init & Path) Run Time Addr Phase Block R.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root (function_body guestFn_get_account) s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Tm:G mid).
{ refine(registered_heap_optional bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower en mid key value D U P Nib Sp Pl Floor Arr _ Get _ _
(heap_account_read_frame true s en tx key eq_refl Phase)(heap_block_read_frame s en bs key eq_refl Block)(cross s en eq_refl R)).
- exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(cross u t (eq_trans Frame(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached (function_body guestFn_get_account) s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg & Links).
pose proof(proj1 Reg)as(hp & os & fs & wm & Ptr & Align & High & L1 & L2 & L3 & L4 & L5 & _).
destruct(Qz156d.returning_empty_account_heap_frame start b u hp Map (Qz45f.declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia) Empty)as(next & Alloc & Keys).
split.
- refine(registered_table_heap_frame b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next
(path_mapped _ _ _ _ Ms At) Reg (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Alloc _ _);apply Keys;cbn;tauto.
- exact(payment_runtime_frame b u bs tx msg fence first owns hp next (proj1 Reg) Alloc Links).
Qed.
End Lookup.
End Qz34e6.

Module Qz34e7.
Import Qz26 Qz329b Qz130e Qza01.
Import Qz34e3 Qz34bf Qz34e4 Qz329a Qz487.
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz2388 Qz238a Qz1a70 Qz226a Qz2269 Qzfa9 Qzd77 Qz2093 Qzf1f Qz12c Qzd Qzf81 Qz2f24 Qzfa6 Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qz1b30 Qz45e Qz200 Qz96 Qz136 Qz2da Qz11e8 Qz36a Qz490 Qzfc5 Qzd6c Qz2f40 Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qzf9d Qz2091 Qz2ef Qz7ca Qz1928 Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz3297 Qz3299 Qz3296 Qz30d2 Qz30d7 Qz30e6 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qzf85 Qz2092 Qz209b Qz2090 Qz1ae9 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_quiet_reads input ctxt s0 k lower (s u h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz15.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer h ev ->guest_arenas h ->guest_arenas s ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
(forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->G x ->Qz1d0.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first ->
G z) ->
forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:launch_fn op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(inner_dispatch_read input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(registered_quiet_sites cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower
Site Hit M (N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Body Run)) Op Run Before After Fr Gap
(executing_stack_data s h ev rec (f_equal (@memory_globals _)Eq) Ex) Buf Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Reg Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(quiet_warm_origin s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as(Setup & Key).
split.
2:{ exact(quiet_warm_writer bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv
Bs Tx Fence Incl (path_mapped _ _ _ _ Mh At) Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_ & _ & _ & _ & R).
exact(bundle_setup_warm cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At) Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:member_name setup_writers f=true /\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R & St & Bank & Cell) & Old & High) & BG) & Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(early_record_writer input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk (proj1 W)(proj2 W) Here x p ls rt rv z At Bx Enter Eval Good)
as(((Sz & _) & Bz) & Keep).
enough(Result:preserves_reservations x z bs tx msg fence first /\Layout z /\G z).
{ destruct Result as(Res & Next & Snap);split;[|exact Snap].
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold gas_cell;rewrite Keep;[exact(Record i I)|rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(regions_compose h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+ intros b c A B;unfold gas_cell in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+ rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
enough(Index:fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first).
{ destruct(bundle_code_writer cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz Index)as(Res & Post).
exact(conj Res(conj Post(Wr f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz Index))). }
destruct Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
change(reached(started_prefix(function_body f0))h site x)in At.
rewrite <-Lf in At,Root,Cbk.
refine(fixed_early_handler_seed input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Qz34e7.

Module Qz34e8.
Import Qz34e5 Qz32b5 Qz32b4.
Import Qz34d3 Qz34e6 Qz34d2 Qz34e7 Qz3206 Qz190f Qz1847 Qzd7d Qzd80.
Import Qz26 Qz329b Qz130e Qza01.
Import Qz34e3 Qz34bf Qz34e4 Qz329a Qz487.
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz238a Qz226a Qz2269 Qzfa9 Qz2093 Qzf81 Qz2f24 Qzfa6 Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qz136 Qz2f40 Qzf9d Qz2091 Qz1928 Qz1cf4 Qz3299 Qz30d2 Qz30d7 Qz279 Qzf85 Qz2092 Qz2090.
Import Qz11ad.
Import Qz34e2.
Import Qz21dd Qz2380 Qz226d Qz2448 Qz1a70 Qz2272 Qzd77 Qz1cbe Qzf1f Qz12c Qzd Qz157f Qz248 Qz1b30 Qz45e Qz200 Qz96 Qz2da Qz11e8 Qz36a Qz24e Qz490 Qzfc5 Qzd6c Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qz2ef Qz2f27 Qz2f42 Qz2f4f Qz7ca Qz30f Qz1d0 Qz489 Qza0 Qza1 Qz3298 Qz3297 Qz32ae Qz328f Qz3296 Qz30e6 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qz209b Qz1ae9 Qzaf Qz9b.
Import Qz26 Qz329b Qz130e Qza01.
Import Qz34e3 Qz34bf Qz34e4 Qz329a Qz487.
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz2388 Qz238a Qz1a70 Qz226a Qz2269 Qzfa9 Qzd77 Qz2093 Qzf1f Qz12c Qzd Qzf81 Qz2f24 Qzfa6 Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qz1b30 Qz45e Qz200 Qz96 Qz136 Qz2da Qz11e8 Qz36a Qz490 Qzfc5 Qzd6c Qz2f40 Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qzf9d Qz2091 Qz2ef Qz7ca Qz1928 Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz3297 Qz3299 Qz3296 Qz30d2 Qz30d7 Qz30e6 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qzf85 Qz2092 Qz209b Qz2090 Qz1ae9 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_paid_accounts input ctxt s0 k lower (s u h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->guest_arenas h ->guest_arenas s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(funds_setup op)h site x ->calls_here site f args ->
reached frame_dispatch_call s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->G x ->Qz1d0.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->lower<=clock z ->
G z) ->
forall pre result,evaluate(funds_setup op,h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
pose proof Origin as(out & O & Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(registered_paid_reads cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel
D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Reg Enter Eval Good Lz Index.
destruct(classic(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost"))as[Kind|Other].
- destruct(bundle_code_snapshot cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap BL After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz (Index Kind))as(R & Q & _).
refine(conj R(conj Q _)).
refine(registered_code_site cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X
input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _ f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz (Index Kind)).
refine(quiet_code_from_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds
input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia) ltac:(lia) Incl _).
exact(quiet_heap_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia) ltac:(lia) Room).
- assert(Cases:f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive")by(clear -Names Other;tauto).
pose proof(Wr site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz)as Next.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+ destruct(paid_bundle_sender cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ (Sender eq_refl) Here
x p ls rt rv z At Enter Eval Good Old)as(R & Q & _);exact(conj R(conj Q Next)).
+ pose proof(paid_dispatch_read input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(paid_bundle_alive cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old)as(R & Q & _);exact(conj R(conj Q Next)).
Qed.
End TrackCache.
End Qz34e8.

Module Qz34e9.
Import Qz45e Qz1ccd.
Import Qz1ccf Qz34d5 Qz33e9 Qza01 Qz22cc.
Import Qz34c6 Qz34cf Qz34b8 Qz34bc Qz190f Qz18bb Qz18b3 Qz3206 Qzd7d Qzd80 Qz1847.
Import Qz34d0 Qz34d2 Qz34bf Qz3427 Qz33ed Qz3342 Qz3302 Qz31cd Qz2ef7 Qz200 Qz490 Qz1a0 Qz30e6 Qz819 Qz257 Qz13fa Qz13fc Qzc8c Qzf20 Qza12.
Import Qz31df Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz22cc Qz226d Qz2276 Qz2448 Qz1a70 Qz2272 Qzd77 Qz1cbe Qzf1f Qzd Qze93 Qz13e3 Qz200 Qz136 Qzd9f Qz490 Qzfc5 Qz26 Qzd6c Qz11a8 Qz483 Qz2efa Qz1f46 Qz1e Qz1abf Qz1abb Qz2ef Qz2f27 Qz2f5b Qz2f2e Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz31e6 Qz31d8 Qz3284 Qz30e6 Qz205c Qz1e3 Qzd81 Qzf Qz15 Qz1e2 Qz1ae9 Qzaf.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.


Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma registered_paid_sender input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
sender_site site=true ->calls_here site(strlit "get_account")args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->
Qz1d0.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
G x ->G z.
Proof.
intros D start builder Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl (out & Init & Path) Nib Sp Pl Bounds KeyGap Room Cover Sub G (Reg & Covered).
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Regions).
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(sender_lookup_address op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr Ev At Yes Here En Ix (runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Regions Key)))as(key & Key & Arg).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct En as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Visit.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Ken:readable_key bs tx msg fence first en key).
{ destruct Key as[K|K];[now left|right].
exact(created_key_keep x en bs tx msg fence first key (preserve_reservations_frame x en _ _ _ _ _ eq_refl) K). }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x en eq_refl Reg)as Re.
split.
+ refine(registered_paid_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia) ltac:(lia) Room ltac:(lia) en z rv key _ Run Lz Arg Ken Re).
exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Rp)).
+ pose proof(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Lz (proj1 Lay) key (readable_key_reads bs tx msg fence first en key Ken (proj2(proj2 Ien))) Arg Ien owns (proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) sel en z Mx (covered_same _ _ _ _ x en eq_refl Covered) _ Dom Byte _ _ _).
* intros h H.
pose proof(proj1(proj1 Re))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(get_account_heap_grows en z (w2n hp) rv (proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max))) Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account,en)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account,en)(proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
* intros b len O L _ addr Cell;apply Frozen;split;[unfold contained_word in Cell;lia|exists b,len;exact(conj(Sub b len O)Cell)].
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.
End TrackCache.
End Qz34e9.

Module Qz34ea.
Import Qza1.
Import Qz18b3 Qzd81.
Import Qz341b Qz214a Qzf0e Qz2ea6 Qz136 Qza0 Qz819.
Import Qz34cc Qz3342 Qz3302 Qz34bc Qz190f Qz18bb Qzd80 Qzd7d Qzc8c Qz13fa Qz257 Qz13fc Qz1a0 Qz1eda Qz161d Qz3206 Qz1847 Qza01.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz505 Qz1d87 Qz224e Qz2147 Qz10bb Qzd77 Qzd Qzb Qz45e Qz200 Qz96 Qz26 Qzd6c Qz11a8 Qz1e Qz95b Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qz31e6 Qz31d7 Qz1e3 Qzf Qz1029 Qz15 Qz9b.
Import Qz326d Qz33fa Qz30e6 Qz31ca Qzf20 Qz1ccd.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem registered_alive_bundle input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X cell dir floor packet (stop:word 64)(owns:word 64->N->Prop) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
under_output start main sys ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
frame_record ev ->startup_stack en ev rec ->G en ->R en ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\G z /\R z /\startup_stack z ev rec.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode G R (out & Init & Origin) Nib Sp Pl Bounds Gap Room Sub Fr Stack Reg Rx Live Run.
destruct(history_alive_bundle input ctxt s0 k sys en z o ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X
D Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run)as(Post & Keep).
split;[exact Post|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz1d0.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz1d0.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(function_body guestFn_is_account_alive)en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
pose proof Bounds as(_ & JB & BA & AT & AF).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns en x eq_refl Reg)as Gx.
assert(Gy:G y).
{ exact(registered_optional_key input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y _ target
D U P Nib Sp Pl ltac:(lia) ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Origin At)))
(reached_trans _ _ _ _ _ _ Sys At) B ltac:(lia) Room Sub Gap eq_refl (or_introl(or_intror Mode)) (proj1 Gx)(proj2 Gx)). }
pose proof(optional_startup_stack input ctxt s0 k x y target _ lower bs pl rows n bo arr tx log builder msg fence first ev rec
D M0 (reached_trans _ _ _ _ _ _ Sys At) (proj1 I) Kp eq_refl Fr (startup_stack_data en x ev rec eq_refl Stack)
U P B ltac:(lia))as Sy.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> Exit.
assert(Same:state_frame z=state_frame last)by(subst z;reflexivity).
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Dg:globals last=globals y)by exact(f_equal snd Data).
pose proof(proj1(proj1 Gy))as(top & _ & _ & _ & H & _).
split.
- apply(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last z Same).
refine(payment_below_heap bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns y last top
My (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room Dom Byte H _ _ Gy).
+ intros;now rewrite Dg.
+ intros q _;exact(f_equal(fun g=>fst g q)Data).
- split;[|exact(startup_stack_data y z ev rec (eq_trans(f_equal (@memory_globals _) Same)Data) Sy)].
apply(covered_same _ _ _ _ last z Same).
destruct(evaluate_invariants _ _ _ _ B)as(Dm & _ & Bt & _).
refine(covered_band dir tx (w2n arr+128) X en last M Rx _ (eq_trans Dom Dm) (eq_trans Byte Bt) _ _ _).
+ intros h H0.
pose proof(proj1(proj1 Gx))as(hp & os & fs & wm & Ptr & _ & Max & _).
change(heap_ptr_at x h)in H0;unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_get_account_optional) x y (w2n hp) _ (proj1 M)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))B)as(q & Q & Span).
exists q;split;[unfold heap_ptr_at;now rewrite Dg|exact(proj1 Span)].
+ rewrite Dg;refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account_optional,x)(proj1 M) _ _ _ B);vm_compute;reflexivity.
+ rewrite Dg;refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account_optional,x)(proj1 M) _ _ _ B);vm_compute;reflexivity.
+ intros base len Own High _ watch Cell;rewrite <-(f_equal (fun st=>memory st watch) Same:memory z watch=memory last watch);apply Keep;split;[unfold contained_word in Cell;lia|exists base,len;auto].
Qed.

Theorem registered_destruction_alive input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet (stop:word 64)(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>store_bundle q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached Qz15.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz1d0.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
under_output start main sys ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop p len ->owns p len) ->
C x ->G x ->R x ->startup_stack x ev rec ->C z /\G z /\R z /\startup_stack z ev rec.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run G R Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(registered_alive_bundle input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first (ev+n2w 240)%w ws X cell dir floor packet stop owns ev rec
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Layout
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) Out Nib Sp Pl Bounds Gap Room Sub Fr (startup_stack_data x y ev rec eq_refl Stack)
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)
(covered_same _ _ _ _ x y eq_refl Covered)
(store_operand x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After (conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) Old) Run).
Qed.
End Qz34ea.

Module Qz34eb.
Import Qz34ea Qz265b Qzf0e Qz1f40.
Import Qz45e Qz1ccd.
Import Qz1ccf Qz34d5 Qz33e9 Qza01 Qz22cc.
Import Qz34c6 Qz34cf Qz34b8 Qz34bc Qz190f Qz18bb Qz18b3 Qz3206 Qzd7d Qzd80 Qz1847.
Import Qz34d0 Qz34d2 Qz34bf Qz3427 Qz33ed Qz3342 Qz3302 Qz31cd Qz2ef7 Qz200 Qz490 Qz1a0 Qz30e6 Qz819 Qz257 Qz13fa Qz13fc Qzc8c Qzf20 Qza12.
Import Qz31df Qz3169.
Import asm.
Import Qz31df Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2380 Qz226d Qz1a70 Qzd77 Qz1cbe Qzf1f Qzd Qzf81 Qz157f Qze93 Qz2f26 Qz13e3 Qz200 Qz96 Qz136 Qz11e8 Qz490 Qzd6c Qz483 Qz2ef2 Qz2efa Qz1f46 Qz1e Qz95b Qz2ef Qz2f49 Qz7ca Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz3283 Qz326d Qz31cf Qz30e6 Qz1e3 Qzf Qz15 Qz1e2 Qz209b Qz1ae9 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma registered_paid_alive input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet (stop:word 64)(owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(funds_setup 241)e site x ->
Qz1d0.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->finish_or_error res ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
rjbL x ev rec x ->
(forall b len,sel b len ->X b len) ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->

let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns sel in
G x ->G fin.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed Bx Incl Origin Nib Sp Pl Bounds KeyGap Room Cover G (Reg & Covered).
destruct(cut_invocation_anchor a u e x fin funds_mark _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(paid_code_success input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call alive_clear
D U Saved (or_introl eq_refl) M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(alive_path_frame _ paid_alive_path _ _ _ (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as Pin.
assert(Small:store_bundle inner bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct(proj1(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X cacheTag inner Pin))
as(Rt & item & address & items & Place & Gap0 & Loc & High & Rows & Sep).
split;[exact(runtime_subset inner bs tx msg fence first sel X Rt Incl)|].
exists item,address,items;refine(conj Place(conj Gap0(conj Loc(conj _ (conj Rows _))))).
- intros b len H;exact(High b len(Incl b len H)).
- intros q I b n0 c sz O;apply(Sep q I b n0 c sz).
destruct O as[O|O];[left;exact(Incl b n0 O)|now right]. }
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x inner eq_refl Reg)as Re.
destruct(registered_alive_bundle input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf msg fence first _ ws sel cell dir floor packet stop owns ev rec
D Site Rp U Saved Lz Floor Before After Work Ien Arg Range Origin Nib Sp Pl Bounds ltac:(lia) Room Cover Fe
(startup_stack_data x inner ev rec eq_refl (proj1(proj1(proj1 Bx)))) Re (covered_same _ _ _ _ x inner eq_refl Covered)
Small Run)as(_ & Post & Read & _).
exact(conj Post Read).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Qz34eb.

Module Qz34ec.
Import Qz34e8 Qz34e9 Qz34eb.
Import Qz34e5 Qz32b5 Qz32b4.
Import Qz34d3 Qz34e6 Qz34d2 Qz34e7 Qz3206 Qz190f Qz1847 Qzd7d Qzd80.
Import Qz26 Qz329b Qz130e Qza01.
Import Qz34e3 Qz34bf Qz34e4 Qz329a Qz487.
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qz238a Qz226a Qz2269 Qzfa9 Qz2093 Qzf81 Qz2f24 Qzfa6 Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qz136 Qz2f40 Qzf9d Qz2091 Qz1928 Qz1cf4 Qz3299 Qz30d2 Qz30d7 Qz279 Qzf85 Qz2092 Qz2090.
Import Qz11ad.
Import Qz34e2.
Import Qz21dd Qz2380 Qz226d Qz2448 Qz1a70 Qz2272 Qzd77 Qz1cbe Qzf1f Qz12c Qzd Qz157f Qz248 Qz1b30 Qz45e Qz200 Qz96 Qz2da Qz11e8 Qz36a Qz24e Qz490 Qzfc5 Qzd6c Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qz2ef Qz2f27 Qz2f42 Qz2f4f Qz7ca Qz30f Qz1d0 Qz489 Qza0 Qza1 Qz3298 Qz3297 Qz32ae Qz328f Qz3296 Qz30e6 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qz209b Qz1ae9 Qzaf Qz9b.
Import Qz26 Qz329b Qz130e Qza01.
Import Qz34e3 Qz34bf Qz34e4 Qz329a Qz487.
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz2388 Qz238a Qz1a70 Qz226a Qz2269 Qzfa9 Qzd77 Qz2093 Qzf1f Qz12c Qzd Qzf81 Qz2f24 Qzfa6 Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qz1b30 Qz45e Qz200 Qz96 Qz136 Qz2da Qz11e8 Qz36a Qz490 Qzfc5 Qzd6c Qz2f40 Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qzf9d Qz2091 Qz2ef Qz7ca Qz1928 Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz3297 Qz3299 Qz3296 Qz30d2 Qz30d7 Qz30e6 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qzf85 Qz2092 Qz209b Qz2090 Qz1ae9 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_paid_setup input ctxt s0 k lower (s u h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->guest_arenas h ->guest_arenas s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
(forall b len,sel b len ->X b len) ->
forall pre result,evaluate(funds_setup op,h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ InX.
pose proof Origin as(out & O & Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
refine(registered_paid_accounts cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel
D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+ exact(registered_paid_sender input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet stop owns sel
D BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ (Sender eq_refl) Here
x p ls rt rv z At Enter Eval Good Origin Nib Sp Pl Bounds KeyGap Room Cover Incl Reg).
+ pose proof(paid_dispatch_read input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
exact(registered_paid_alive cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet stop owns sel
D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old Bx InX Origin Nib Sp Pl Bounds KeyGap Room Cover Reg).
Qed.
End TrackCache.
End Qz34ec.

Module Qz34ed.
Import Qz2ef.
Import Qz34bf Qz28e0 Qz260d Qz12c Qzf0e.
Import Qz3169 Qz31d4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz23e3 Qz23e5 Qz2260 Qz2331 Qz1f60 Qz2259 Qz225f Qz1cbe Qzd Qz13eb Qz13e3 Qz200 Qz136 Qz24e Qzd9f Qz1c4c Qzd6c Qz483 Qz487 Qz1f40 Qz1d1 Qz1e Qz95b Qz7ca Qz1928 Qz1d0 Qza0 Qza1 Qz31cf Qz30e6 Qz1e3 Qzf Qz15 Qz982 Qzaf Qzb4.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma registered_paid_exit input ctxt s0 k lower (s h t:S) f0 r ev rec ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->Qz13e3.executing_stack_state s ev rec ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\Reg x in
(forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre) ->
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->rjbL h ev rec pre ->Layout pre ->Reg mid /\driver_stack_placed mid) ->
Reg t /\driver_stack_placed t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->rejection_tail pre t ev ->
Reg t /\driver_stack_placed t).
{ intros pre Mp ((Ex & _) & _) (L & Snap) Tail.
destruct(creation_site pre ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Watch:copy_watch pre pre bs tx msg fence first ev rec (ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
destruct(refund_read_frame pre t Path)as(Dom & Byte & Keys).
split;[|exists ev,rec;auto].
exact(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t
Mp Dom Byte Keys (refund_below_scratch pre t Path) Snap). }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & L).
destruct(Reject t (mapped_preserved _ _ _ _ Early Mh) LiveP L(rejection_tail_same t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & L).
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ destruct(Reject pre (mapped_preserved _ _ _ _ Run Mh) LiveP L Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(function_body f0)h begin_generic en ->guest_arenas en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys A) _).
destruct(evaluate(begin_generic,en))as[res z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Here Exec E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(funds_success f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
destruct(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP L)as(Post & child & cr & F & Floor & Fit & Stack).
split.
- refine(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t
(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Mh Reach)) _ Post).
exact(conj(f_equal (@globals 64 _) Back)(conj(f_equal (@memaddrs 64 _) Back)(conj(f_equal (@be 64 _) Back)
(fun a _=>f_equal(fun x=>memory x a)Back)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(startup_stack_data mid t child cr (f_equal (@memory_globals _)Back) Stack)))).
Qed.
End Loss.
End TrackCache.
End Qz34ed.

Module Qz34ee.
Import Qz18b3.
Import Qz1197 Qz11a8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz226d Qz2448 Qzf1f Qzd Qz13e3 Qz45e Qz200 Qz136 Qz490 Qzfc5 Qz26 Qz2efa Qz1e Qz2ef Qz2f2e Qz3011 Qz7ca Qz1d0 Qza0 Qz244d Qz1e3 Qzd81 Qzf Qz15 Qz1ae9 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma registered_sender_tables input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->

forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->caller_table_links pre ->
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\readable_current_key h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(paid_sender_result input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))
Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)
as((Cells & Reg) & (R & _ & Reads) & Journal).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Time bs tx Bs Ts)as(Order & Linked & _).
assert(Tables:indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first)
by exact(conj R(conj Reads(conj Order Linked))).
destruct(runtime_readable_sender 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Cells)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End Qz34ee.

Module Qz34ef.
Import Qz34d3 Qz34e6 Qz34d2 Qz34e7 Qz3206 Qz190f Qz1847 Qzd7d Qzd80.
Import Qz26 Qz329b Qz130e Qza01.
Import Qz34e3 Qz34bf Qz34e4 Qz329a Qz487.
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz2388 Qz238a Qz1a70 Qz226a Qz2269 Qzfa9 Qzd77 Qz2093 Qzf1f Qz12c Qzd Qzf81 Qz2f24 Qzfa6 Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qz1b30 Qz45e Qz200 Qz96 Qz136 Qz2da Qz11e8 Qz36a Qz490 Qzfc5 Qzd6c Qz2f40 Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qzf9d Qz2091 Qz2ef Qz7ca Qz1928 Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz3297 Qz3299 Qz3296 Qz30d2 Qz30d7 Qz30e6 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qzf85 Qz2092 Qz209b Qz2090 Qz1ae9 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma registered_quiet_setup input ctxt s0 k lower (s u h t:S) op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet (stop:word 64) (owns sel:word 64->N->Prop):
let bytes:=w2n stop-w2n packet in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
under_output start frame_dispatch_call s ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(None,u) ->lower<=clock u ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
placed_frame_buffer h ev ->guest_arenas h ->guest_arenas s ->
(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\G pre /\gas_cell pre ev 88=gas_cell h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out & O & Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(registered_quiet_reads cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel
D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 _).
refine(registered_code_site cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X
input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _).
refine(quiet_code_from_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds
input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia) ltac:(lia) Incl _).
exact(quiet_heap_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia) ltac:(lia) Room).
Qed.
End TrackCache.
End Qz34ef.

Module Qz34f0.
Import Qz769.
Import Qz1e3.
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
Import Qz23a7 Qz21d7 Qz23a3 Qz23a2 Qz23b3 Qz12c Qzd Qz258 Qz13e3 Qzda6 Qz18e Qz96 Qz2d0 Qz136 Qzd9f Qz1b31 Qz4f7 Qzf73 Qz1e Qzddd Qz2d2 Qzf0c Qz2ef Qzee1 Qz1d0 Qza0 Qza1 Qzf03 Qz4ae Qzecf Qzf Qz982 Qzf68 Qzaf.
Import Qz36a Qz13b8 Qz363 Qz13e2 Qz352.
Import Qz23b4 Qz23b5 Qz3c6 Qz122d.
Import Qz23b6 Qz196e.
Import Qz21d9 Qz1f63 Qz4fb Qz788 Qz257 Qzdfe Qze0d Qz1a0.
Import Qz1c65 Qz13c4 Qz13c3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz23b7 Qz1b33 Qz1d02 Qzf0e Qz377 Qz1928 Qzef0 Qz15.

Lemma quiet_child_stack input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->message_site s t ev rec ->
driver_stack_placed t.
Proof.
intros D Root Ms Ga Fr0 Gap0 ((Ev & Old & Emp0 & _) & _)
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len).
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(output_open_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:continuation_word en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(mapped_preserved _ _ _ _ Open Me)as Mo.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Placed & _).
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(resume_output_marks begin_generic s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(frame_open_saved_link en opened ev rec(n2w 1)msg _ (proj1 Me) Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(frame_open_disjoint_memory en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg _ Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->gas_cell entry msg i=gas_cell site msg i).
{ intros i I;apply HighCell;rewrite frame_slot_offset by lia;lia. }
assert(Final:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact(f_equal (@memory_globals _) Outer)|rewrite Last;exact Fin]. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }

assert(At:reached Qz15.entry_call (set_clock k s0) (function_body guestFn_frame_start) entry)
by exact(reached_trans _ _ _ _ _ _ Root LocalStart).
assert(Ready:startup_stack entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(installed_frame_words input ctxt s0 k _ _ entry (strlit "evm_empty") D At (or_introl eq_refl)).
- apply(placed_stack_from_fields opened entry child Placed).
+ intros a (i & I & ->);apply Above.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+ destruct Placed as(base & height & cap & f & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & Bot & Fits & Max).
rewrite Gentry;exists f,top;auto. }
assert(Q:quiet_transfer entry (load_table(memory entry) child 112)).
{ pose proof(load_cell_word entry child 112)as L;rewrite Ptr in L;injection L as E;rewrite <-E.
exact(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell Qt). }
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(startup_stack_data final t child cr Final
(initialized_quiet_start_stack input ctxt s0 k entry final child cr out D At Men Ready Fr Gap Q Body)).
Qed.
End Qz34f0.

Module Qz34f1.
Import Qz34f0 Qz34db Qz34bf Qz1928 Qzd80 Qzd77 Qz2172 Qz257 Qz13fa Qz13fc Qz30f Qz465 Qz309 Qz45f.
Import Qz31d4 Qz3169.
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
Import alignment.
Import Parameters.
Import Qz23b7 Qz23a7 Qz23a3 Qz260c Qz23ef Qz2616 Qzd Qz13e3 Qz45e Qz136 Qze0d Qz36a Qz490 Qz26 Qzd6c Qz1f40 Qz1e Qz13b8 Qzfa Qz2ef Qzf69 Qz1d0 Qza1 Qz30e6 Qz31d6 Qz279 Qz1e3 Qzf Qz15 Qz982 Qz1a0 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma registered_quiet_push input ctxt s0 k op (h pre en mid:S) ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes (owns sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body(opcode_decl op)) h ->
(op=244 \/op=250) ->
evaluate(started_prefix(function_body(opcode_decl op)),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body(opcode_decl op))h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->frame_record ev ->w2n rec+104<=w2n ev ->log_between en ev rec ->
current_chain en ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
w2n sponge_frontier<=w2n ws ->w2n bs<=w2n arr+128 ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
pinned_bundle cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->
let Reg:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
Reg pre ->Reg mid /\driver_stack_placed mid.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch ((Stack & _) & _ & Arena) Fr Sep Log Cs N Front Low Sub LayoutPre Reg Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:guest_arenas en).
{ unfold guest_arenas,arena_pointers;rewrite <-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Stack)as St.
pose proof(reached_message_site en mid ev rec (proj1 Men) Aen Fr Sep St Log Args Launch)as Push.
pose proof(child_entry_at en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(quiet_launch_keys en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_ & q & address & items & (_ & Cache) & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as At.
split.
2:{ exact(quiet_child_stack input ctxt s0 k en mid ev rec D At Men Aen Fr Sep St Push). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qz45f.declaration_base _ _ _ D).
assert(Range:heap_in_range en).
{ destruct Aen as(p & fp & sp & (H & _) & B & L & _ & _ & _ & A & _).
exists p;exact(conj H(conj B(conj L A))). }
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(begin_generic,en) At eq_refl _ _ Launch Logic.I (N.le_0_l _) Range)as(stop & Hz & _ & Lim & Al).
pose proof(child_heap_growth en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(world_startup input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
destruct LayoutPre as(_ & item & ad & inner & (Placed & Cache0) & _).
destruct(cache_slot_below_block pre ws bs item (proj1 Cache0) Placed)as(_ & Bound).
refine(registered_world_interval pre mid bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes top stop sel
(mapped_preserved _ _ _ _ Prefix (path_mapped _ _ _ _ M GlobalHit)) Sub Low Htop Init Hz Al
(conj Growth Lim) _ Dom Byte _).
- intros name [<-|[<-|[<-|[<-|[]]]]];rewrite(f_equal snd Data:globals pre=globals en).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (begin_generic,en)(proj1 Men) _ _ _ Launch);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (begin_generic,en)(proj1 Men) _ _ _ Launch);vm_compute;reflexivity.
- intros a Above Below;apply Mem;lia.
Qed.
End TrackCache.
End Qz34f1.

Module Qz34f2.
Import Qz34bf Qz28e0 Qz260d Qz12c Qzf0e.
Import Qz31d4 Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e0 Qz2260 Qz2331 Qz2259 Qz2258 Qz225f Qzd Qz13eb Qz13e3 Qz200 Qz136 Qzd9f Qz1c53 Qz1c4c Qzd6c Qz377 Qz483 Qz1c55 Qz487 Qz1f40 Qz1d1 Qz1e Qz95b Qz986 Qz2ef Qz7ca Qz1928 Qzf69 Qz1d0 Qza0 Qza1 Qz31cf Qz30e6 Qz279 Qz1e3 Qzf Qz15 Qz982 Qzb4.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma registered_quiet_exit input ctxt s0 k lower (s h t:S) f0 r ev rec ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->Qz13e3.executing_stack_state s ev rec ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X /\Reg x in
(forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
rjbL h ev rec pre /\Layout pre /\gas_cell pre ev 88=gas_cell h ev 88) ->
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->Layout pre ->gas_cell pre ev 88=gas_cell h ev 88 ->
(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->Reg mid /\driver_stack_placed mid) ->
Reg t /\driver_stack_placed t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->rejection_tail pre t ev ->
Reg t /\driver_stack_placed t).
{ intros pre Mp ((Ex & _) & _) (L & Snap) Tail.
destruct(creation_site pre ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Watch:copy_watch pre pre bs tx msg fence first ev rec (ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
destruct(refund_read_frame pre t Path)as(Dom & Byte & Keys).
split;[|exists ev,rec;auto].
exact(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t
Mp Dom Byte Keys (refund_below_scratch pre t Path) Snap). }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1c53.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
-
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & (Pin & Rpre) & Log).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP (conj Pin Rpre) Log (ex_intro _ _ eq_refl) (One eq_refl))as(Post & child & cr & F & Floor & Fit & Stack).
pose proof(One eq_refl)as Final.
split.
- refine(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t
(mapped_preserved _ _ _ _ E (path_mapped _ _ _ _ Mh R)) _ Post).
exact(conj(f_equal (@globals 64 _) Final)(conj(f_equal (@memaddrs 64 _) Final)(conj(f_equal (@be 64 _) Final)
(fun a _=>f_equal(fun x=>memory x a)Final)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(startup_stack_data mid t child cr (f_equal (@memory_globals _)Final) Stack)))). }
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E No)as Depth.
exact(Reject pre (mapped_preserved _ _ _ _ Run Mh) LiveP (conj Pin Rpre) (rejection_tail_sound h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & (Pin & Rpre) & Log);exact(Reject t (mapped_preserved _ _ _ _ Early Mh) LiveP (conj Pin Rpre)(rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & (Pin & Rpre) & Log).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre (mapped_preserved _ _ _ _ Run Mh) LiveP (conj Pin Rpre) (throw_generic_tail h pre en mid t f0 ev exn Mh Run Data R A (ex_intro _ empty Empty) Ga E F)).
Qed.
End Loss.
End TrackCache.
End Qz34f2.

Module Qz34f3.
Import Qz34b7 Qzf0e.
Import Qz34d9.
Import Qz1197.
Import Qz1f41 Qz2448 Qz2f0a.
Import Qz45e Qz1a0.
Import Qzd80 Qzd7d.
Import Qz34d8 Qz34bf Qz3302 Qz34bc Qz190f Qz3206 Qz1847 Qz18d2 Qzf20.
Import Qz3169 Qz31d4.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2439 Qz29c2 Qz2efe Qz2f14 Qz1f43 Qz1f44 Qz2ef2 Qz2ff3 Qz30b2 Qz30b3 Qz30af Qz32aa Qz2ff4.
Import Qz241f Qz2438 Qz290b Qz2440 Qz243a Qz29db Qz1f5e Qzd6e Qz12c Qz2d4 Qz257 Qz788 Qzb Qz2f12 Qz125c Qz12dc Qz2d0 Qz136 Qz1ee4 Qz1dd Qzf70 Qz30b1 Qz31e1 Qz30ca Qz32a7 Qz2fa6 Qz1d85 Qzf05 Qz89e.
Import Qz34da Qz34de Qz34e0 Qz34b6 Qz2172 Qz23a7 Qz2456 Qz1a70 Qz2452 Qz2629.
Import Qz23ba Qz23fd Qz2460 Qz2459 Qz13c3 Qz45e Qz96 Qz377 Qza14 Qza1 Qz31cf Qz32a4 Qz32b8 Qz32a5 Qz32a6 Qz31ca Qz31d6.
Import Qz1d8a.
Import Qz34ec Qz34ed Qz34ee Qz24e Qz1cbe.
Import Qz22cc Qz226d Qz262a Qz245f Qz2448 Qzd77 Qz17f3 Qzf1f Qzd Qz1b30 Qz200 Qze0d Qz36a Qzd9f Qz490 Qzfc5 Qzd6c Qz483 Qz2efa Qz1e Qz95b Qz13b8 Qz2ef Qz7ca Qz1928 Qz1d0 Qza0 Qz32b6 Qz10c0 Qz3296 Qz3012 Qz30e6 Qz1e3 Qzd81 Qz1a68 Qzf Qz1197 Qz15 Qz982 Qz1a0 Qz209 Qz1ae9 Qzaf Qz9b.
Import Qz23a3.
Import Qz34ef Qz34f1 Qz34f2 Qz13e2 Qz363.
Import Qz34d3 Qz34e6 Qz34d2 Qz34e7 Qz3206 Qz190f Qz1847 Qzd7d Qzd80.
Import Qz26 Qz329b Qz130e Qza01.
Import Qz34e3 Qz34bf Qz34e4 Qz329a Qz487.
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz2388 Qz238a Qz1a70 Qz226a Qz2269 Qzfa9 Qzd77 Qz2093 Qzf1f Qz12c Qzd Qzf81 Qz2f24 Qzfa6 Qz2f3f Qz2f26 Qz2f25 Qz13e3 Qz1b30 Qz45e Qz200 Qz96 Qz136 Qz2da Qz11e8 Qz36a Qz490 Qzfc5 Qzd6c Qz2f40 Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qzf9d Qz2091 Qz2ef Qz7ca Qz1928 Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz3297 Qz3299 Qz3296 Qz30d2 Qz30d7 Qz30e6 Qz279 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qzf85 Qz2092 Qz209b Qz2090 Qz1ae9 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.


Import Qz13fd Qzddd Qz2458.
Local Example open_keys:forallb(fun key=>forallb(Qz257.entry_ok key opening_calls)(functions guestAst) &&
Qz257.keeps_key key opening_calls (function_body guestFn_frame_open))(strlit "ws"::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma registered_creation_frame sel ws kb input ctxt s0 k lower (a u z last e:S) ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns (chosen:word 64->N->Prop) m v ca sender (sp:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
under_output start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
w2n sponge_frontier<=w2n ws ->pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
frame_record ev ->w2n rec+104<=w2n ev ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
reached frame_dispatch_call a open_target z ->
start_bindings z ev rec m(n2w 2) ->scalar_locals z(strlit "csnap"::resume_args) ->
guest_arenas z ->qbb e ev rec z ->indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first ->
gas_cell z m 32=panSem.Word ca ->created_key z bs tx msg fence first ca ->
gas_cell z m 16=panSem.Word sender ->readable_key bs tx msg fence first z sender ->
w2n m+176<=w2n sp ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->
Q z ->evaluate(open_target,z)=(Some(panSem.Return v),last) ->Q last /\driver_stack_placed last.
Proof.
intros D boot builder base U P Nib Sp Pl (o & Out & Origin) DRun Time J0 Bounds Front Seed Incl RoomP Cover Fr Sep Q
Reach (_ & Ez & Cz & Cm & Kind) Sc Arena Bank Tbl Target K From Sender Room Ptr Held Eval.
pose proof(reached_trans _ _ _ _ _ _ Out Origin)as Site.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(executing_scratch_ptr z ev rec(proj1(proj1 Bank)))as(top & H & Bound0 & Cap).
rewrite Ptr in H;injection H as <-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_packet_site frame_dispatch_call a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & Other & Call & End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(prelude_frame_tables z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach (proj1 journal_globals_fixed));exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper;[exact From|rewrite frame_slot_offset by lia;lia]. }
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender
(preserve_reservations_trans z op entry _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)) Sender). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ At DRun Call)).

destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(De:memaddrs entry=memaddrs z)by(rewrite(reached_domain _ _ _ _ At);symmetry;exact(reached_domain _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).

assert(Keys:forall key,List.In key (strlit "ws"::catalog_opcode_keys) ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)open_keys key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;split;reflexivity).
pose proof(path_mapped _ _ _ _ M Entry)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Entry (or_introl eq_refl))as Em.
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
split.
2:{ assert(St:startup_stack entry child cr).
{ refine(creation_stack_at_start op opened entry ev rec m child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) _ _ _ Bound Msg Tag Open G Act C Other Fc Em).
- unfold active_child;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge. }
exists child,cr;refine(conj Fc(conj Bottom(conj Gap _))).
exact(startup_stack_data final last child cr End
(paid_start_placed input ctxt s0 k lower entry final child cr out m D M Entry Mi St Fc Gap Bottom Link Mode U P TimeE Call)). }
assert(Started:Q final).
2:{ refine(quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen Owned RoomP final last
(mapped_preserved _ _ _ _ Call Mi) _ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dl(eq_sym(eq_trans Df De)))(conj(eq_trans Bl(eq_sym(eq_trans Bf Be0)))
(fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(registered_paid_start bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen Owned RoomP entry final child cr out
Mi Em Act C Fc Bottom Gap _ Call).
intros p y r Pro Eq Body Flow.
pose proof(N.le_trans _ _ _ TimeE(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Call Body))as TimeP.
pose proof(reached_trans _ _ _ _ _ _ Entry Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
assert(Initial:Q p).
{ refine(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen Owned RoomP z p Mz
(eq_trans(f_equal (@memaddrs 64 _)Eq) De) (eq_trans(f_equal (@be 64 _)Eq) Be0) _ _ Held).
- intros key I;rewrite(f_equal globals Eq:globals p=globals entry);exact(Keys key (or_intror I)).
- intros q L;rewrite(f_equal memory Eq:memory p=memory entry);apply Lower;lia. }
destruct Seed as(_ & item & ad & inner & (Placed & Cache) & _).
destruct(cache_slot_below_block a ws bs item (proj1 Cache) Placed)as(_ & Limit).
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & World & _).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals Eq:globals p=globals entry),Keys by now left.
rewrite(dispatch_journal input ctxt s0 k a _ z (strlit "ws") D Site Reach ltac:(split;vm_compute;reflexivity));exact World. }
assert(Ap:active_child p child)by(change(active_child(state_frame p)child);now rewrite Eq).
pose proof Bounds as(BL & LB & BA & AT & AF).
refine(registered_paid_prologue bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen
(fun b len H=>Cover b len(or_introl H)) ltac:(lia) Owned RoomP input ctxt s0 k p y child (cr+n2w 103)%w lower r ws
D Visit Ap Fc ltac:(lia) _ _ Front ltac:(lia) W Initial Body Flow TimeP _).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite Eq;exact Fresh.
- intros w High;exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child m D U P Entry ltac:(now rewrite Call) Act Fc Link Bottom Mode Pro Eq w ltac:(lia)).
- assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory Eq:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals Eq).
exact(registered_paid_switch buf cell dir floor packet stop owns chosen input ctxt s0 k lower p r y child m
bs pl rows n bo arr tx log msg fence first sender ca D U P Visit
(ex_intro _ o(conj Out(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ At Pro))))
Nib Sp Pl Bounds RoomP Cover Incl Initial Body TimeP Ap Fc (eq_trans(Cells _ _)Link)
(indexed_transfer_tables_same_data entry p _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Te)
ltac:(now rewrite H) (eq_trans(Cells _ _)Sent) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ Eq) SenderEntry)
(readable_key_keep entry p _ _ _ _ _ ca (preserve_reservations_frame entry p _ _ _ _ _ Eq) (or_intror Ke))).
Qed.
End TrackCache.
End Qz34f3.

Module Qz34f4.
Import Qza1.
Import Qz1928 Qzf0e Qz34f3.
Import Qz34d9.
Import Qz1197.
Import Qz1f41 Qz2448 Qz2f0a.
Import Qz45e Qz1a0.
Import Qzd80 Qzd7d.
Import Qz34d8 Qz34bf Qz3302 Qz34bc Qz190f Qz3206 Qz1847 Qz18d2 Qzf20.
Import Qz3169 Qz31d4.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22cc Qz241f Qz2439 Qz29c2 Qzd6e Qzd77 Qz12c Qz2d4 Qzb Qz2efe Qz2f12 Qz2f14 Qz1f43 Qz200 Qz96 Qz136 Qz26 Qzd6c Qz1f44 Qz2ef2 Qz1e Qz2ff3 Qz2ef Qz7ca Qzf70 Qz1d0 Qz130e Qza0 Qz30b1 Qz30b2 Qz30b3 Qz31e1 Qz30af Qz32aa Qz2ff4 Qz31cf Qz2fa6 Qz30e6 Qz31ca Qz1e3 Qzf Qz1d85 Qz15 Qzf05 Qza01 Qzaf.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma registered_creation_open sel ws kb input ctxt s0 k lower (a u w mid e:S) ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns (chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->
under_output start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
frame_record ev ->w2n rec+104<=w2n ev ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->evaluate(sc_call,w)=(None,mid) ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
Q w ->exists child z last rv ca sender (sp:word 64),reached frame_dispatch_call a open_target z /\
start_bindings z ev rec child(n2w 2) /\scalar_locals z(strlit "csnap"::resume_args) /\
guest_arenas z /\qbb e ev rec z /\indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first /\
gas_cell z child 32=panSem.Word ca /\created_key z bs tx msg fence first ca /\
gas_cell z child 16=panSem.Word sender /\readable_key bs tx msg fence first z sender /\
w2n child+176<=w2n sp /\FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord child) /\
Q z /\evaluate(open_target,z)=(Some(panSem.Return rv),last) /\state_frame mid=state_frame last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap
((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous) Launch Run Q (Reg & Covered).
destruct Under as(out & Init & Route).
pose proof(reached_trans _ _ _ _ _ _ Init Route)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(normal_sc_open w mid ev rec(proj1 Mw)(proj2(launch_forget w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)
as(child & s & z & caller & last & rv & Same & Seed & Kind & Names & R & Frame & Pre & Data & At & Bind & RunO & Exit & Keys).
subst caller.
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(rebind_launch_for w s msg Frame Seed Launch)as Start.
destruct(launch_tables_at_live s bs pl rows n bo arr tx log builder msg fence first Start
(lookup_indexes_frame w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:prelude_indexed s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(indexed_prelude_parent input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base (qbb_frame e w s ev rec Frame Bank) Pre))as Iz.
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1(qbb_frame e w s ev rec Frame Bank))))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite Body).
assert(Qs:Q s)by exact(conj(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg)
(covered_same _ _ _ _ w s Frame Covered)).
pose proof(registered_creation_prelude bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z
D U P Nib Sponge Bl Arr (ex_intro _ out(conj Init Route)) Path Body Cut Ms T J Geo GapKey Sub RoomP Cover Cm Cell K Kind Sp Pre Qs)as Qz.
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
assert(Child:child=m).
{ destruct Bind as(_ & _ & _ & L & _).
unfold has_word in Cm,L;rewrite Names in L by auto;rewrite Cm in L;now injection L. }
subst child.
exists m,z,last,rv,ca,sender,sp.
refine(conj Visit(conj Bind(conj Keys(conj (creation_open_arenas input ctxt s0 k lower _ a z D U P Root Visit Time)
(conj Iz(conj Tz(conj _ (conj Kz(conj _ (conj _ (conj Room(conj _ (conj Qz(conj RunO Exit)))))))))))))).
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All Cr)].
- rewrite Close by(cbn;tauto);exact Sp.
Qed.

Lemma registered_stack_frame (x y:S):state_frame y=state_frame x ->driver_stack_placed x ->driver_stack_placed y.
Proof.
intros E (ev & rec & Fr & Lo & Hi & St).
exists ev,rec;exact(conj Fr(conj Lo(conj Hi(startup_stack_data x y ev rec (f_equal (@memory_globals _)E) St)))).
Qed.

Lemma registered_creation_child sel ws kb input ctxt s0 k lower (a u w mid e:S) v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns (chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n sponge_frontier<=w2n ws ->pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
under_output start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
w2n(block_key_address bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
frame_record ev ->w2n rec+104<=w2n ev ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
let Q:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
Q w ->launch_for w msg ->evaluate(sc_call,w)=(v,mid) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
Q mid /\(v=None ->driver_stack_placed mid).
Proof.
intros D start builder base U P Nib Sponge Bl Front Bundle Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap
Seed Q Held Launch Run Cases.
assert(Arr:w2n pl<=w2n arr+128)by(destruct Geo as(BL & LB & BA & _);lia).
destruct Cases as[->|[err ->]].
- destruct(registered_creation_open sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen
D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap Seed Launch Run Held)
as(child & z & last & rv & ca & sender & sp & Visit & Bind & Keys & Arena & Bank & Tables & To & Key & From & Read & Space & Ptr & Qz & Call & Exit).
destruct(registered_creation_frame cacheTag sel ws kb input ctxt s0 k lower a u z last e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen child rv ca sender sp
D U P Nib Sponge Bl Under Body Cut Journal Geo Front Bundle Sub RoomP Cover Fr Gap Visit Bind Keys Arena Bank Tables To Key From Read Space Ptr Qz Call)as((R & C) & Stack).
split;[|intro;exact(registered_stack_frame last mid Exit Stack)].
exact(conj(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last mid Exit R)
(covered_same _ _ _ _ last mid Exit C)).
- split;[|discriminate].
exact(registered_creation_throw cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first err cell dir floor packet stop owns chosen
D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Seed Launch Run Held).
Qed.
End TrackCache.
End Qz34f4.

Module Qz34f5.
Import Qz3169 Qz31d4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzef2 Qzeec Qz505 Qz2629 Qzd77 Qz1bd7 Qze14 Qzd Qz972 Qz258 Qzb Qz2e89 Qz136 Qz9d Qz9c Qz2da Qz1c4c Qzd6c Qz1cc2 Qz1cc0 Qz487 Qz1974 Qz1f42 Qz1f41 Qz1f44 Qz1c2f Qz1e Qz49e Qzee9 Qz2ef Qz4a8 Qz30f Qz489 Qza1 Qz30af Qz30b7 Qz30b9 Qz2fe9 Qz30e6 Qz31ca Qz31d6 Qz4a1 Qz1248 Qzf Qz1029 Qz13fe Qz1a0 Qz1e2 Qzc7 Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz31e1 Qz34dd Qz13fd Qz1d8a.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).

Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Context (Reg:S->Prop).
Hypothesis Older:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->Reg x ->Reg y.
Local Abbreviation Current:=(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Let FullState:=fun x=>Current x /\delayed_registration Reg x.

Lemma force_creation (x:S):FullState x ->Current x /\Reg x.
Proof.
intros(L & y & M & (G & D & B & Low) & R).
exact(conj L(Older y x M D B ltac:(intros;now rewrite G) Low R)).
Qed.

Lemma creation_full_local (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
FullState x ->qbb o ev rec z ->FullState z.
Proof.
intros Fr Gap G D B Keep (L & Del) Iz.
split;[exact(creation_registered_local cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X Before After x z Fr Gap G D B Keep L Iz)|].
refine(delay_move Reg x z (conj G(conj D(conj B _))) Del).
intros q H;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia].
Qed.
Lemma creation_full_data (x z:S):
frame_record ev ->w2n rec+104<=w2n ev ->memory_globals z=memory_globals x ->
memaddrs z=memaddrs x ->be z=be x ->FullState x ->FullState z.
Proof.
intros Fr Gap E D B L.
exact(creation_full_local x z Fr Gap (f_equal snd E:globals z=globals x) D B
(fun q _=>f_equal (fun m=>m q)(f_equal fst E:memory z=memory x)) L (qbb_data o x z ev rec E (proj1(proj1(proj1 L))))).
Qed.

Lemma creation_full_store (x z:S) dst val r:
frame_record ev ->w2n rec+104<=w2n ev ->slot_write[64;72;184]dst val=true ->
FullState x ->evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->FullState z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1(proj1 L)))as Ix.
pose proof(store_light_q x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr w Sp (proj1(proj1(proj1(proj1 Ix)))) A V)as(i & wv & In & -> & ->).
refine(creation_full_local x z Fe Gap (proj2(store_keeps_bindings _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In refund_frame_fields]in In|-*;tauto.
Qed.

Lemma creation_full_clear (x z:S) r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->FullState x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->FullState z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(retclear_light_r x z o ev rec r Mx Fe Gap(proj1(proj1(proj1 L)))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1(proj1(proj1 L)))))as Sx.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@avoids_evm_error HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qzc7.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(ordinary_call_exit _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(creation_full_local x y Fe Gap G D B _ L Iz) end.
intros q Free;apply Keep;intros i I;apply Free;cbn[refund_frame_fields List.In]in I|-*;tauto.
Qed.
Lemma creation_full_gas root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
calls_here site f args ->preserves_invocation root h FullState site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 L)))as Ix.
pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Free:forall q,(forall i,List.In i (184::refund_frame_fields) ->q<>(ev+n2w i)%w) ->
forall i,List.In i [64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[refund_frame_fields List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(charge_inv_q root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_full_local x z Fr Gap
(charge_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ state_charge_leaves r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q (Free q H)).
- pose proof(credit_inv_light root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(creation_full_local x z Fr Gap
(credit_globals c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(slot3_body_keep c z ev _ [strlit "min"] r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q (Free q H)).
Qed.

Lemma creation_full_stack root (h:S) site f args:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
stack_effect f=true ->calls_here site f args ->preserves_invocation root h FullState site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At Live Enter Run Flow.
destruct(force_creation x Live)as(L & G).
split;[exact(creation_registered_stack cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
destruct(stack_call_catalog_observation root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(delay_here Reg z (mapped_preserved _ _ _ _ Run Mx)(Older x z Mx D B _ Low G)).
intros k I;apply Keys;apply in_or_app;now right.
Qed.

Lemma creation_checked_full (s t:S) stmt r writers:
checked_extra_effects reject_special(create_direct writers)stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->Current s ->Reg s ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s (fun x=>Current x /\Reg x) site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->Current t /\Reg t.
Proof.
intros Check M Fe Gap Init Seed Writers Run Flow.
apply force_creation.
pose proof(fun x z=>creation_full_data x z Fe Gap)as T.
refine(mapped_lexical_check stmt s FullState (fun p=>reject_special p || arithmetic_read_only(arithmetic_reader 5)p)
(writes_or_reads(create_direct writers)) M (fun x z _=>T x z) _ _ Check r t (conj Init(delay_here Reg s M Seed)) Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold reject_special in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply retclear_shape in Rc;subst q.
exact(creation_full_clear x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(creation_full_store x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args CheckFn Here.
apply orb_true_iff in CheckFn as[Ar|CheckFn].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s FullState f Ar T M site args Here). }
unfold create_direct in CheckFn;rewrite !orb_true_iff in CheckFn.
destruct CheckFn as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply lexical_invocation_from_reached.
exact(creation_full_stack stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s FullState _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply lexical_invocation_from_reached.
exact(creation_full_gas stmt s site f args M Fe Gap (or_introl Cg) Here).
+ apply bool_decide_spec in Credit;apply lexical_invocation_from_reached.
exact(creation_full_gas stmt s site f args M Fe Gap (or_intror Credit) Here).
+ intros x p ls rt rv z Route L Enter Body Fl.
destruct(Writers site f args Wr Here x p ls rt rv z Route (force_creation x L) Enter Body Fl)as(Post & Next).
exact(conj Post(delay_here Reg z (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Route))) Next)).
Qed.
End LocalWrite.
End TrackCache.
End Qz34f5.

Module Qz34f6.
Import Qz34f5 Qz13fd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2448 Qz2e3 Qz143a Qzdaa Qz1bd7 Qz1cc8 Qz2e89 Qz45e Qz200 Qz136 Qz24e Qzd6c Qz483 Qz1c2d Qz487 Qz1d1 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz2fea Qz31e1 Qz31e3 Qz2fe9 Qz1248 Qzf Qz15 Qz1c54.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Context (Reg:S->Prop).
Hypothesis Older:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->Reg x ->Reg y.
Local Abbreviation Live:=(fun x=>creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\Reg x).
Lemma covered_creation_data (x y:S):
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->memory_globals y=memory_globals x ->
memaddrs y=memaddrs x ->be y=be x ->Live x ->Live y.
Proof.
intros M Fr Gap E D B (State & Held).
split;[exact(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After x y Fr Gap E D B State)|].
refine(Older x y M D B _ _ Held).
- intros key _;now rewrite (f_equal snd E:globals y=globals x).
- intros q _;now rewrite (f_equal fst E:memory y=memory x).
Qed.

Lemma covered_creation_stage (en:S) p mark c yes b (s t:S) r arm:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
prefix_target mark [] p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->launch_flow v ->Live y) ->
checked_extra_effects reject_special(create_direct arm)yes=true ->
(forall u,reached gc_body en yes u ->forall site f args,arm f=true ->calls_here site f args ->
preserves_lexical_invocation yes u Live site f args) ->
reached gc_body en p s ->evaluate(p,s)=(r,t) ->finish_or_error r ->
Live t \/exists m last,reached gc_body en b m /\Live m /\evaluate(b,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s /\
reached gc_body en(Seq(If c yes panLang.Skip)b)u /\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(mapped_preserved _ _ _ _ Exec Ms)as Mp.
refine(covered_creation_data pre u Mp Fr Gap
(eq_sym Data) _ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->launch_flow v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try (injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(creation_checked_full cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Reg Older u m _ v arm L (path_mapped _ _ _ _ M Site) Fr Gap (proj1 Iu) (proj2 Iu) (ArmSites u SiteB) E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(covered_creation_data last t (mapped_preserved _ _ _ _ Bind (path_mapped _ _ _ _ M Site)) Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
End TrackCache.
End Qz34f6.

Module Qz34f7.
Import Qz45e Qz1ccd.
Import Qz1ccf Qz34d5 Qz33e9 Qza01 Qz22cc.
Import Qz34c6 Qz34cf Qz34b8 Qz34bc Qz18bb Qz18b3 Qzd80 Qz1847.
Import Qz34d0 Qz34d2 Qz34bf Qz3427 Qz33ed Qz3342 Qz3302 Qz31cd Qz2ef7 Qz200 Qz490 Qz1a0 Qz30e6 Qz819 Qz257 Qz13fa Qz13fc Qzc8c Qzf20 Qza12.
Import Qz34f5 Qz31e3 Qz190f Qz3206 Qzd7d.
Import Qz3169 Qz31db Qz31df Qz848.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz2e9 Qz21df Qz2346 Qz2276 Qz2462 Qz2448 Qzd77 Qzd Qz1cc8 Qz2e89 Qz2f62 Qze93 Qz45e Qz200 Qz2d0 Qz136 Qz24e Qzd9f Qz26 Qzd6c Qz11a8 Qz487 Qz1f46 Qz1e Qze13 Qz1abf Qz1abb Qz2ef Qz2f2a Qz7ca Qz30f Qz1d0 Qz130e Qz2fea Qz31e1 Qz30af Qz31d8 Qz3033 Qz31cf Qz1248 Qz205c Qz1e3 Qzf Qz1029 Qz15 Qz1e2.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma covered_creation_sender sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->active_child h ev ->empty_word h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h
(fun x=>creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order (out & Init & Origin) Nib Sp Pl Bounds KeyGap Room Cover Sub G Here x p ls rt r z Route
(Live & Reg & Covered) Enter Body Fl.
split;[exact(creation_sender_registered cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
Decl Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L.
destruct L as(_ & _ & _ & Index & _).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(creation_sender_path h x site args (proj1 M) At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(cut_invocation_anchor a u h x z gc_m1 gc_body site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0 & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(readable_key_regions bs tx msg fence first h c addr
(regions_frame h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
pose proof Bounds as(BL & LB & BA & AT & AF).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)as Re.
split.
+ refine(registered_paid_getter bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower Decl U P Nib Sp Pl ltac:(lia) ltac:(lia) Room ltac:(lia) c z rv addr _ Body Lz Addr Kc Re).
exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Origin Rp)).
+ pose proof(history_getter_tracked input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr (readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic))) Addr Ic owns (proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Body)as(DomainZ & _ & ByteZ & _).
refine(covered_band dir tx (w2n arr+128) chosen c z Mx (covered_same _ _ _ _ x c eq_refl Covered) _ DomainZ ByteZ _ _ _).
* intros h0 H.
pose proof(proj1(proj1 Re))as(hh & os & fs & wm & PtrZ & _ & Max & _).
unfold heap_ptr_at in PtrZ,H;rewrite PtrZ in H;injection H as <-.
destruct(get_account_heap_grows c z (w2n hh) rv (proj1 Mx) (ex_intro _ hh(conj PtrZ(conj(N.le_refl _)Max))) Body)as(topZ & Q & Span).
exists topZ;exact(conj Q(proj1 Span)).
* refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account,c)(proj1 Mx) _ _ _ Body);vm_compute;reflexivity.
* refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account,c)(proj1 Mx) _ _ _ Body);vm_compute;reflexivity.
* intros b len O LowZ _ watch CellZ;apply Frozen;split;[unfold contained_word in CellZ;lia|exists b,len;exact(conj(Sub b len O)CellZ)].
Qed.

Lemma covered_creation_prefix sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->G h ->
evaluate(before_mark gc_m1 gc_body,h)=(r,t) ->launch_flow r ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t /\G t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order Under Nib Sp Pl Bounds KeyGap Room Cover Sub G L Gh Run Flow.
assert(Owned:owns packet (w2n stop-w2n packet))by(apply Cover;right;auto).
refine(creation_checked_full cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G
(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen Owned Room) h t _ r create_get
(proj1 creation_pointer_checks)M Fr Gap L Gh _ Run Flow).
intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
destruct (proj1 L) as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(covered_creation_sender sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet stop owns chosen
D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Under Nib Sp Pl Bounds KeyGap Room Cover Sub Here).
Qed.
End TrackCache.
End Qz34f7.

Module Qz34f8.
Import Qz45e Qz329e Qz34d6 Qz34bf Qz3206 Qz1847 Qzd7d Qzd80 Qz34bc Qz190f Qz3302.
Import Qz329d Qz3169 Qz31d4.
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
Import HostMemory.
Import extra.
Import Qz2e9 Qz2346 Qz22cc Qz241f Qz2448 Qz1a70 Qzd6e Qzd77 Qzd Qzb Qz1cc8 Qz2f92 Qz2f08 Qz2f6d Qz1f43 Qz2f64 Qz17d9 Qz200 Qz136 Qz24e Qzd6c Qz483 Qz1f46 Qz1e Qz95b Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz2fa7 Qz31da Qz30c1 Qz31e1 Qz31e8 Qz2ffa Qz31cf Qz2ffb Qz1248 Qz1e3 Qzf Qz1197 Qz1029 Qz15 Qza01.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma covered_creation_nonce_site sel ws kb input ctxt s0 k lower (a u en o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
forall branch h root,(branch=gc_col /\root=gc_col \/branch=gc_rest2 /\root=before_mark sc_mark gc_rest2) ->
reached gc_body en branch h ->
creation_journal_names a log ->
(exists child,contract_for h child msg) ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation root h(fun x=>creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap Under Nib Sp Pl Bounds Room Cover Sub G branch h root Kind At (Journal & Cap) (child & Packet)
site args Here x p ls rt r z Route (State & Reg & Covered) Enter Body Fl.
split;[exact(creation_nonce_registered cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal (ex_intro _ child Packet)
site args Here x p ls rt r z Route State Enter Body Fl)|].
pose proof(proj1 State)as Live.
destruct Live as(Bank & Quiet & Words & Ix & Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(lreach_reached _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached frame_dispatch_call a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rh Reach)
(call_site_child x site _ args p ls rt Here Enter)).
- exact(proj2(cut_invocation_anchor a u h x z sc_mark gc_rest2 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit & L).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
destruct(nonce_site h x child hit site args Mh Act L Here)as(Gas & Names & ->).
destruct(contract_at_live x child bs pl rows n bo arr tx log builder msg fence first
(contract_gas_for h x child msg Packet Gas Names) Ix)as(Tables & Floor & sender & Sender & Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[Qz2346.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qz2448.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qz1a70.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
assert(Jc:creation_journal_names c log).
{ split;[exact J|].
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj2 journal_globals_fixed));exact Cap. }
destruct Bounds as(BL & LB & BA & AT & AF).
exact(covered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns c z rv sender a chosen
D U P Nib Sp Pl ltac:(lia) ltac:(lia) Under Visit Tc Sub Room Cover Addr Kc Jc
(conj BL(conj LB(conj BA(conj AT AF)))) High Body Time
(conj(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)
(covered_same _ _ _ _ x c eq_refl Covered))).
Qed.
End TrackCache.
End Qz34f8.

Module Qz34f9.
Import Qzd77 Qz170b Qzf11 Qza0f.
Import Qz1a0.
Import Qz3342.
Import Qz341a Qz34ba Qz338d Qz3302 Qz34bc Qz18bb Qz18b3 Qz1f3f Qzf0e Qz1f46 Qz20ed Qz224c Qz1aef Qz13fa Qz257 Qz13fc Qzd7d Qz136.
Import Qz34b9 Qz1f32 Qz34bf Qz31e5 Qz819.
Import Qz3169 Qz31db Qz31df Qz848.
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
Import extra.
Import ListNotations.
Import Qzd80 Qz2e9 Qz234b Qz22cc Qz2118 Qz1a70 Qz25ef Qz1f34 Qz2172 Qzd77 Qz12c Qzd Qzb Qz1cc8 Qz2f1d Qz2f1c Qz2f1e Qz17d9 Qz136 Qz24e Qzd6c Qz11a8 Qz2ef2 Qz1f46 Qz1e Qze02 Qz1abe Qz36b Qz169d Qz30f Qza0 Qz24ac Qz31e1 Qz30b6 Qz30b5 Qz31cf Qz30e6 Qz1248 Qz169b Qzf Qz819 Qza12 Qz1029 Qz848 Qz1a0 Qze32.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma covered_creation_warm sel ws kb (a e o s:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet bytes (owns chosen:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len,chosen b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen in
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(fun x=>creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Bs Tx Fence Incl G Here x p ls rt r z Route (Live & (Reg & Links) & Covered) Enter Body Fl.
split;[exact(creation_warm_registered cacheTag sel ws kb a e o s ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L.
destruct L as(Ix & Quiet & Words & Idx & Pack).
assert(E:x=s /\args=Qz234b.warm_args).
{ change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(u & _ & L)]];[contradiction Here| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[-> ->]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
exact(warm_address_no_evm(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(creation_warm_run s z p ls rt rv M Enter Body)as(t & Run & Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(proj1 Idx)as(hp & old & fresh & warm & Ptr & Al & Lim & _).
destruct(Tr hp Ptr)as(row & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
destruct(creation_setter_view s t ev (table_address row) ca M K Ev (conj D(eq_trans Link Slot)) Run)
as(en & fin & value & Entry & ExitFin & Names & Tab & Key & V & SetCall).
pose proof(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Idx)as(Rm & Cache & IdxE).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en msg 152=Word(table_address row))by(rewrite(f_equal(fun x=>gas_cell x msg 152)Entry:gas_cell en msg 152=gas_cell s msg 152);exact Slot).
assert(H:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
pose proof(truncate_row_data s en hp row (f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry) Row)as Re.
pose proof(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(created_access_key en bs tx msg fence first ca hp row Ce SlotE H (proj1 Re))as Query.
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns s en Entry
(conj Reg(conj Links(covered_incl s dir _ _ chosen owns Incl Covered))))as(A & B & C).
pose proof(registered_warm_query en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns
row hp ca _ value Bs Tx Fence Me A B C (or_introl SlotE) Re H (or_intror Query) Tab Key V SetCall)as Post.
assert(End:state_frame z=state_frame fin)by exact(eq_trans(eq_sym Exit)ExitFin).
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns fin z End Post)as(Az & Bz & _).
refine(conj(conj Az Bz)(covered_same _ _ _ _ fin z End _)).
destruct(warm_query_owned en fin bs tx msg fence first row hp ca _ value owns Bs Tx Fence
Me (proj1 A) (or_introl SlotE) Re H (or_intror Query) Tab Key V SetCall)as(_ & W & _ & top & Pt & Grow).
destruct(evaluate_invariants _ _ _ _ SetCall)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) chosen en fin Me (covered_same _ _ _ _ s en Entry Covered) _ Dom Byte _ _ _).
- intros h Ph;unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-;exists top;auto.
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_htab_set,en)(proj1 Me) _ _ _ SetCall);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_htab_set,en)(proj1 Me) _ _ _ SetCall);vm_compute;reflexivity.
- intros b len O _ _ addr Cell;exact(W b len addr (Incl b len O) Cell).
Qed.
End TrackCache.
End Qz34f9.

Module Qz34fa.
Import Qz31e7.
Import Qz31e2 Qz3169 Qz31d3 Qzd80.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2e9 Qz505 Qz234b Qz22cc Qz1a70 Qz2359 Qzd77 Qzd Qzb Qz1cc8 Qz2e89 Qz2f1f Qz2f64 Qz2f1d Qz2f1e Qze93 Qz17d9 Qz45e Qz200 Qz136 Qz24e Qz26 Qzd6c Qz11a8 Qz483 Qz2ef2 Qz1f46 Qz1e Qz95b Qz2ef Qz7ca Qz169d Qz30f Qz1d0 Qz130e Qza0 Qz30bc Qz30b4 Qz31e1 Qz31e4 Qz31e5 Qz31e6 Qz31d7 Qz31cf Qz1248 Qz169b Qz1e3 Qzf Qz1d85 Qz1029 Qz15.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qza1.
Import Qz18b3 Qzd81.
Import Qz341b Qz214a Qzf0e Qz2ea6 Qz136 Qza0 Qz819.
Import Qz34cc Qz3342 Qz3302 Qz34bc Qz190f Qz18bb Qzd80 Qzd7d Qzc8c Qz13fa Qz257 Qz13fc Qz1a0 Qz1eda Qz161d Qz3206 Qz1847 Qza01.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz505 Qz1d87 Qz224e Qz2147 Qz10bb Qzd77 Qzd Qzb Qz45e Qz200 Qz96 Qz26 Qzd6c Qz11a8 Qz1e Qz95b Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qz31e6 Qz31d7 Qz1e3 Qzf Qz1029 Qz15 Qz9b.
Import Qz326d Qz33fa Qz30e6 Qz31ca Qzf20 Qz1ccd.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3441 Qz22cc Qz1a70 Qz34bf.
Theorem created_alive_registered input ctxt s0 k sys (en z:S) ret lower bs pl rows n bo arr tx log buf msg fence first target (X:word 64->N->Prop) cell dir floor packet (stop:word 64)(owns:word 64->N->Prop) :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
let G:=fun u=>registered_heap u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
let R:=covered_reads dir (w2n arr+128)(w2n tx)X (F:=HostMemory.HostMemory) in
under_output start main sys ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,X b len ->owns b len) ->G en ->R en ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->G z /\R z.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode G R (out & Init & Origin) Nib Sp Pl Bounds Gap Room Sub Incl Reg Rx Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz1d0.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz1d0.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(function_body guestFn_is_account_alive)en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
pose proof Bounds as(BL & JB & BA & AT & AF).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns en x eq_refl Reg)as Gx.
assert(Gy:G y).
{ exact(registered_optional_key input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y _ target
D U P Nib Sp Pl ltac:(lia) ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Origin At)))
(reached_trans _ _ _ _ _ _ Sys At) B ltac:(lia) Room Sub Gap eq_refl (or_intror(created_key_keep en x _ _ _ _ _ _ (preserve_reservations_frame en x _ _ _ _ _ eq_refl)Mode)) (proj1 Gx)(proj2 Gx)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> Exit.
assert(Same:state_frame z=state_frame last)by(subst z;reflexivity).
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Dg:globals last=globals y)by exact(f_equal snd Data).
pose proof(proj1(proj1 Gy))as(top & _ & _ & _ & H & _).
split.
- apply(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last z Same).
refine(payment_below_heap bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns y last top
My (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room Dom Byte H _ _ Gy).
+ intros;now rewrite Dg.
+ intros q _;exact(f_equal(fun g=>fst g q)Data).
- apply(covered_same _ _ _ _ last z Same).
destruct(evaluate_invariants _ _ _ _ B)as(Dm & _ & Bt & _).
refine(covered_band dir tx (w2n arr+128) X en last M Rx _ (eq_trans Dom Dm) (eq_trans Byte Bt) _ _ _).
+ intros h H0.
pose proof(proj1(proj1 Gx))as(hp & os & fs & wm & Ptr & _ & Max & _).
change(heap_ptr_at x h)in H0;unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(returning_marked_heap_floor (function_body guestFn_get_account_optional) x y (w2n hp) _ (proj1 M)
ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))B)as(q & Q & Span).
exists q;split;[unfold heap_ptr_at;now rewrite Dg|exact(proj1 Span)].
+ rewrite Dg;refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_get_account_optional,x)(proj1 M) _ _ _ B);vm_compute;reflexivity.
+ rewrite Dg;refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_get_account_optional,x)(proj1 M) _ _ _ B);vm_compute;reflexivity.
+ intros base len Own High _ watch Cell;rewrite <-(f_equal (fun st=>memory st watch) Same:memory z watch=memory last watch);refine(created_alive_word input ctxt s0 k sys en z ret lower bs pl rows n bo arr tx log buf msg fence first target owns watch
D Sys Visit U P Time Sponge Ix Addr Mode (proj1(proj1 Reg)) _ Whole).
split;[unfold contained_word in Cell;lia|exists base,len;exact(conj(Incl base len Own)Cell)].
Qed.
Section TrackCache.
Context (cacheTag:storage_pin).
Lemma covered_creation_alive sel ws kb input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(fun x=>creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Under Nib Sp0 Pl Bounds KeyGap Room Cover Sub G Here x p ls rt r z Route (Live & Reg & Covered) Enter Body Fl.
split;[exact(creation_alive_registered cacheTag sel ws kb input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L0.
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz234b.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names & Created & _).
assert(K:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Names;exact K0).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock w)) z ex (proj1 Mx) Body). }
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz234b.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
exact(created_alive_registered input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca chosen cell dir floor packet stop owns
D Site Rp U P Lz Floor Index Addr Cx Under Nib Sp0 Pl Bounds ltac:(lia) Room Cover Sub
(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w en eq_refl Reg)
(covered_same _ _ _ _ w en eq_refl Covered) Body).
Qed.
End TrackCache.
End Qz34fa.

Module Qz34fb.
Import Qza01 Qz1a70 Qz819 Qzf20.
Import Qz31e8 Qz3442 Qz3208 Qz3209 Qz18d2 Qz34c8 Qz3342 Qz34bc Qz190f Qz18bb Qzd80 Qzd7d Qzc8c Qz13fa Qz257 Qz13fc Qz1a0 Qz3302 Qz3206 Qz1847 Qz34bf.
Import Qz31df Qz31d4 Qz3169 Qz31de.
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
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2e9 Qz234c Qz22cb Qz234b Qz22cc Qz2367 Qz1a70 Qzd77 Qzd Qzb Qz1cc8 Qz2f2c Qz2f34 Qz2f1f Qz2f64 Qz2f1d Qz2f1e Qz17d9 Qz45e Qzda6 Qz200 Qz136 Qz1ccf Qz24e Qzd9f Qz26 Qzd6c Qz11a8 Qz483 Qz2ef2 Qz1f46 Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz36b Qz169d Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qz31e0 Qz30bd Qz30c0 Qz31e1 Qz31e7 Qz31d8 Qz3033 Qz31cf Qz30e6 Qz769 Qz1248 Qzc41 Qz205c Qz169b Qz1e3 Qzf Qz1d85 Qz1029 Qz15.
Import Qz8a6 Qz9f8 Qz2e83.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma covered_creation_deploy sel ws kb input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(fun x=>creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Under Nib Sp0 Pl Bounds KeyGap Room Cover Sub Extra Here x p ls rt r z Route (Live & Reg & Covered) Enter Body Fl.
split;[exact(creation_deploy_registered cacheTag sel ws kb input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L0.
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz234b.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw & CreatedW & Iw & _).
assert(Kw:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Nw;exact K0).
assert(Aw:active_child w ev).
{ destruct(creation_setter_view s w ev (load_table(memory s)ev 168) ca M K0 Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Warm)
as(en & endw & rv & Entry & Exit & _ & _ & _ & _ & RunW).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
unfold active_child;rewrite(f_equal globals Exit:globals w=globals endw),
(htab_set_frame_keys en endw _ (proj1 Me) RunW _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(creation_key_after_alive input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P (reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M) Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active & Iq & Cq & Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive ev q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(creation_gas_key q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created & K).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz234b.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep x en bs tx msg fence first ca (preserve_reservations_frame x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(transient_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x en eq_refl Reg)as Re.
split.
* destruct Under as(out & Init & Path).
destruct Cx as(Al & _ & X & RX & Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X (proj1(proj1 Re)) RX)as Both.
pose proof(created_address_owned en bs tx msg fence first ca wide Both (or_intror Address) Al)as Query.
destruct Bounds as(BL & LB & BA & AT & AF).
destruct(payment_deploy_links _ (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide en z rv
D U P Nib Sp0 Pl ltac:(lia) ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path Rp))) V Body Lz Room
(fun b len H=>or_introl(Cover b len H)) (ex_intro _ ca(conj Addr Query))
(payment_deploy_setters _ (or_introl eq_refl) en lower bs tx msg fence first wide ca Mx
ltac:(left;apply Cover;left;left;left;left;auto) ltac:(left;apply Cover;left;left;right;auto) Addr Query)
(conj Both(proj2(proj1 Re))) (proj2 Re))as((Tables & Cat) & Links).
exact(conj(conj(runtime_table_restriction z bs tx msg fence first wide owns (fun p len H=>or_introl H) Tables)Cat)Links).
* destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) chosen en z Mx (covered_same _ _ _ _ x en eq_refl Covered) _ Dom Byte _ _ _).
-- intros h H.
pose proof(proj1(proj1 Re))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(returning_marked_heap_floor (function_body guestFn_account_deployable) en z (w2n hp) _ (proj1 Mx)
eq_refl eq_refl eq_refl (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(top & Pt & Span).
exists top;exact(conj Pt(proj1 Span)).
-- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_account_deployable,en)(proj1 Mx) _ _ _ Body);vm_compute;reflexivity.
-- refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_account_deployable,en)(proj1 Mx) _ _ _ Body);vm_compute;reflexivity.
-- intros b0 len O High _ watch Cell.
destruct Bounds as(BL & LB & BA & AT & AF).
refine(deploy_word owns watch frame_dispatch_call a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index (proj1(proj1 Re)) _).
split;[unfold contained_word in Cell;lia|exists b0,len;exact(conj(Sub b0 len O)Cell)].
Qed.
End TrackCache.
End Qz34fb.

Module Qz34fc.
Import Qz45e Qz2fea Qz487 Qza1.
Import Qz34f6 Qz34f5 Qz34f7 Qz34f8 Qz34f9 Qz34fa Qz34fb Qz34bf Qz190f Qz3206 Qz1847 Qzd7d Qzd80 Qz31e4 Qz2e89 Qz13fd.
Import Qz329d Qz3169 Qz31d4.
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
Import HostMemory.
Import extra.
Import Qz2e9 Qz2346 Qz22cc Qz241f Qz2448 Qz1a70 Qzd6e Qzd77 Qzd Qzb Qz1cc8 Qz2f92 Qz2f08 Qz2f6d Qz1f43 Qz2f64 Qz17d9 Qz200 Qz136 Qz24e Qzd6c Qz483 Qz1f46 Qz1e Qz95b Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz2fa7 Qz31da Qz30c1 Qz31e1 Qz31e8 Qz2ffa Qz31cf Qz2ffb Qz1248 Qz1e3 Qzf Qz1197 Qz1029 Qz15 Qza01.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem covered_creation_to_start sel ws kb input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
creation_journal_names a log ->G en ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=fun x=>creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x in
Q t \/exists m last,reached gc_body en gc_rest2 m /\Q m /\evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last /\
(exists child,contract_for m child msg) /\
(forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation(before_mark sc_mark gc_rest2)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder Work High Before After U P Site R Body Low M Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub G Journal Held Init Run Flow Q.
pose proof Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & Lo & Hi & Aa & _).
assert(Sender:named_sender en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10 (split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached gc_body en gc_rest1 w ->receipt_entry msg a w ev).
{ intros w At;exact(proj2(receipt_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached gc_body en branch h ->(branch=gc_col \/branch=gc_rest2) ->
exists child,contract_for h child msg).
{ intros branch h At Kind;refine(receipt_nonce_path msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(receipt_warmed_index msg a w s ev (path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
assert(Owned:owns packet (w2n stop-w2n packet))by(apply Cover;right;auto).
pose proof(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen Owned Room)as Older.
pose proof(covered_creation_nonce_site cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen
D Work High Before After U P Site R Body Low M Fr Gap Under Nib Front Pl Bounds Room Cover Sub)as Nonce.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct creation_pointer_checks as(_ & Short & Reads & Inc).
pose proof(covered_creation_stage cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older en)as Stage.
destruct(Stage _ _ _ _ _ en t r (fun _=>false) M Fr Gap C1
(fun y v=>covered_creation_prefix cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first y v cell dir floor packet stop owns chosen
D Work Before After U P Site R Body Low M Fr Gap Target Floor Order Under Nib Front Pl Bounds High Room Cover Sub Init Held)
Short ltac:(intros x _ site f args Bad;discriminate Bad)(reached_root _ _) Run Flow)
as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
pose proof(proj2(named_reads_from_sender input ctxt s0 k lower a u en m ev bs tx msg fence first
D U P Site R Body Low M Sender Visit)ca Arg Key Link)as ReadSeed.
pose proof(path_mapped _ _ _ _ M Visit)as Mm.
assert(Prefix:forall y v,evaluate(before_mark gc_m2 gc_rest1,m)=(v,y) ->launch_flow v ->Q y).
{ intros y v.
refine(creation_checked_full cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older m y _ v create_reads
Reads Mm Fr Gap (proj1 Im) (proj2 Im) _).
intros site f args Name Here.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct ReadSeed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & L & T & K & C & _).
exact(covered_creation_warm cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet (w2n stop-w2n packet) owns chosen
Before After Mm Fr Gap L T K C ltac:(apply Cover;left;left;left;left;auto) ltac:(apply Cover;left;left;right;auto)
ltac:(apply Cover;left;right;auto) Sub Here).
- apply bool_decide_spec in A;subst f.
exact(covered_creation_alive cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet stop owns chosen
D Work Before After U P Site (reached_trans _ _ _ _ _ _ R Visit)Body Low Mm Fr Gap ReadSeed Under Nib Front Pl Bounds High Room Cover Sub Here).
- apply bool_decide_spec in B;subst f.
exact(covered_creation_deploy cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet stop owns chosen
D Work Before After U P Site (reached_trans _ _ _ _ _ _ R Visit)Body Low Mm Fr Gap ReadSeed Under Nib Front Pl Bounds High Room Cover Sub Here). }
destruct(Stage _ _ _ _ _ m last r create_inc M Fr Gap C2 Prefix Inc
ltac:(intros x A site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f;
exact(Nonce gc_col x gc_col (or_introl(conj eq_refl eq_refl)) A Journal (Contract _ _ A (or_introl eq_refl)) site args Here))
Visit Rest Flow)as[Done|(y & z & Hit & Iy & Tail & Final)].
- left;exact(covered_creation_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older
last t (mapped_preserved _ _ _ _ Rest Mm) Fr Gap (f_equal (@memory_globals HostMemory.HostMemory) Exit)
(f_equal memaddrs Exit)(f_equal be Exit) Done).
- pose proof(Contract _ _ Hit (or_intror eq_refl))as Facts.
right;exists y,z;refine(conj Hit(conj Iy(conj Tail(conj (eq_trans Exit Final)(conj Facts _))))).
exact(Nonce gc_rest2 y _ (or_intror(conj eq_refl eq_refl))Hit Journal Facts).
Qed.
End TrackCache.
End Qz34fc.

Module Qz34fd.
Import Qz329f Qz34fc Qz34f6 Qz34f5 Qz34bf Qz190f Qz3206 Qz1847 Qzd7d Qzd80 Qz45e Qz13fd Qze74 Qz13fc.
Import Qz329d Qz3169 Qz31d4.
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
Import HostMemory.
Import extra.
Import Qz22cc Qz21e1 Qz2e3 Qz143a Qzd77 Qz101e Qzdaa Qz17f3 Qze07 Qze05 Qzd Qzb Qz1cc8 Qz2e89 Qz2f92 Qz1f43 Qz2f0d Qz157f Qz45f Qz17d9 Qz200 Qz136 Qz24e Qz26 Qzd6c Qz483 Qz1c2d Qz487 Qz1d1 Qz1e Qz959 Qz2ef Qz7ca Qz7d9 Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz30c3 Qz31e1 Qz329e Qz2fed Qz31cf Qz1248 Qz1e3 Qzf Qz1d85 Qz1029 Qz15 Qza01 Qz1c54 Qze06.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).

Lemma covered_creation_child sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args cell dir floor packet bytes (owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
owns packet bytes ->w2n msg+176<=w2n packet ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen in
preserves_lexical_invocation(before_mark mark body)h(fun x=>creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here Owned Room G x p ls rt r z Route (State & Reg) Enter Body Fl.
split;[exact(creation_child_registered cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args
D Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route State Enter Body Fl)|].
pose proof(proj1 State)as Live.
destruct Live as(Ix & Quiet & Words & Idx & Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qz45f.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(child_entry_arguments(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(child_message_globals(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & _ & _ & _ & Gm).
change(globals z=globals x |+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
refine(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room x z
(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')) Dom Byte _ Keep Reg).
intros key I;rewrite Gm,FLOOKUP_UPDATE;vm_compute in I;repeat destruct I as[<-|I];try contradiction;reflexivity.
Qed.

Theorem covered_creation_launch sel ws kb input ctxt s0 k lower (a u en o e t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet (stop:word 64)(owns chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first) packet stop b len ->owns b len) ->
(forall b len,chosen b len ->owns b len) ->
let G:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen in
creation_journal_names a log ->G en ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
let Q:=fun x=>creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x /\G x in
Q t \/exists h z w last v,reached gc_body en gc_rest2 h /\Q h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(r,z) /\reached gc_rest2 h sc_call w /\Q w /\
evaluate(sc_call,w)=(v,last) /\state_frame t=state_frame last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start builder Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub G Journal Held Init Run Flow Q.
pose proof Seed as(_ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(covered_creation_to_start cacheTag sel ws kb input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet stop owns chosen
D Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub Journal Held Init Run Flow)
as[Done|(h & z & At & Bank & Rest & Exit & Info & Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Owned:owns packet (w2n stop-w2n packet))by(apply Cover;right;auto).
pose proof(quiet_older bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (w2n stop-w2n packet) owns chosen Owned Room)as Older.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->launch_flow v ->Q pre).
{ intros pre v Prefix Good.
refine(creation_checked_full cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older h pre _ v tail_effect
tail_pointer_check Mh Fr Gap (proj1 Bank) (proj2 Bank) _ Prefix Good).
intros site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(covered_creation_child sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first sc_mark gc_rest2 site args cell dir floor packet (w2n stop-w2n packet) owns chosen
D Before After U P Site (reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here Owned Room). }
assert(Cases:evaluate(prefix,h)=(r,z) \/
exists w last,caller_path sc_mark (Seq sc_call(panLang.Return(panLang.Const(n2w 1)))) w gc_rest2 h /\
reached gc_body en (Seq sc_call(panLang.Return(panLang.Const(n2w 1)))) w /\
evaluate(Seq sc_call(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w & last & Path & Visit & _ & Bind).
right;exists w,last;auto.
- exact(throwing_prefix_path _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w & last & Path & Visit & Bind)].
{ left;assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
exact(covered_creation_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older z t (mapped_preserved _ _ _ _ Rest Mh) Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(covered_creation_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older pre w (mapped_preserved _ _ _ _ Exec Mh) Fr Gap
(eq_sym Data) _ _ (Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ (cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Ret)|(_ & Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as <- <-;
try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+ exfalso;exact(start_child_no_return w last ret Test).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End TrackCache.
End Qz34fd.

Module Qz34fe.
Import Qzd80 Qz13fc.
Import Qz31d4 Qz3169 Qz31df.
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
Import Qz21dd Qz2393 Qz21e0 Qz2360 Qz237f Qz237e Qz237a Qz233d Qz2f37 Qz45e Qz136 Qzfc5 Qzd6c Qz428 Qz1e Qz2ef Qz30e6 Qz31d6 Qzf Qz1a0 Qzaf Qz9b.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz34db Qz34bf Qz34dd Qz1d8a Qzd74 Qzd77 Qzd81 Qza0 Qz1d0 Qzf.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Packet.
Context (e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable ws kb buf:word 64.
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Context (cell dir packet:word 64)(floor bytes:N)(owns chosen:word 64->N->Prop).
Let Reg:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen.
Definition creation_registered_watch (x:S):=
(((copy_watch e x ev ev ev ev ev ev rec watch /\
(pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz3169.account_snapshot e x bs tx /\delayed_registration Reg x)) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words e x rec).

(* The allocator boundary forgets the code field of x. Use the last
   mapped state retained by delayed_registration for the low interval. *)
Lemma creation_registered_pair second early:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n bs<=w2n arr+128 ->
w2n rec<=w2n watch ->mapped e ->keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->w2n sponge_frontier<=w2n bs ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pair_rule(creation_cut early second)e(creation_registered_watch).
Proof.
intros Sub Low Level M Layout Floor Fe Gap Front Before After.
apply pair_from_output;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(heap_next hp size)).
{ destruct I as(((_ & _) & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
enough(Out:fresh_output x z hp(heap_next hp size)).
{ destruct I as((((_ & Cell) & Ix & Snap & Del) & Buf & Ga) & Words).
destruct(fresh_stack x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz & Bz & Az & Wz).
assert(Iz:pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(world_bundle cacheTag x z hp _ bs pl rows n bo arr tx log buf msg fence first ws kb sel H T Al Span Dom Byte _ Before After _ Ix).
- intros key A;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- intros q Lo End;apply Keep;lia. }
assert(Empty:Qz21dd.preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
assert(Sz:Qz3169.account_snapshot e z bs tx).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(account_snapshot_trans e x z bs tx Snap
(pin_world_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z hp Ix H Dom Byte _)).
intros q Lo End;apply Keep;lia. }
assert(Next:Reg z).
{ destruct Del as(y & My & (Gy & Dy & By & Wy) & Init).
destruct Out as[H T Al Span G Dom Byte Keep High].
refine(registered_world_interval y z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp _ chosen
My Sub Low _ Init T Al Span _ _ _ _).
- unfold heap_ptr_at in *;now rewrite <-Gy.
- intros key A;rewrite <-Gy;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- now rewrite Dom,Dy.
- now rewrite Byte,By.
- intros q Lo End;rewrite Keep,Wy;try reflexivity;change(w2n heap_limit)with scratchStart in Span;lia. }
pose proof(mapped_preserved _ _ _ _ Run Me)as Mz.
refine(conj(conj(conj(conj Empty Cz)(conj Iz(conj Sz(delay_here Reg z Mz Next))))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(creation_scratch e en second _ M Layout (cut_discard_origin early second e en f args Visit))as ScratchE.
destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(entry:=set_locals ls(dec_clock en))in *.
refine(writer_fresh x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:heap_ptr_at entry(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells entry z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- exact(create_output_frame entry z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
- exact(create2_output_frame entry z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
Qed.
End Packet.
End TrackCache.
End Qz34fe.

Module Qz34ff.
Import Qz31d4 Qz3169 Qz31df.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz21e0 Qz233f Qz2331 Qz237a Qz2448 Qz21e2 Qzd77 Qz2f3a Qz157f Qz45f Qz362 Qz1b30 Qz45e Qz200 Qz136 Qzfc5 Qz26 Qzd6c Qz483 Qz1c07 Qz1caf Qz428 Qz1cc6 Qz487 Qz2ef2 Qz2efa Qz1f40 Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz3298 Qz30aa Qz32a1 Qz32a0 Qz31cf Qz3296 Qz30a9 Qz30e6 Qz31ca Qz1e3 Qzf Qz15 Qz2f5e Qzaf Qzb4.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Section TrackCache.
Context (cacheTag:storage_pin).

Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz32a2 Qz34fe Qz34bf Qz34dd Qz1e.
Lemma registered_creation_expand sel ws kb (start e x z:S) site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet bytes (owns chosen:word 64->N->Prop):
owns packet bytes ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
panSem.code start=guest_table ->reached Qz15.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
creation_registered_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q cell dir packet floor bytes owns chosen x ->
Qz1d0.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
creation_registered_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q cell dir packet floor bytes owns chosen z.
Proof.
intros Owned Room Before After Cs Root Here Mx Fr Gap Clear ((((_ & Cell) & Bundle & Snap & Del) & Buf & Ga) & Words) Enter Body Fl.
set(Reg:=quiet_registration bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen).
pose proof(delay_force Reg (quiet_operand_keep bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room) x Del)as Live.
destruct(setup_log_site x ev rec 88 Fr Gap (proj1 Cell) eq_refl)as(_ & _ & _ & _ & Slot).
assert(Id:preserves_regions x x bs tx msg fence first).
{ intros own R;exists own;split;auto. }
destruct(registered_quiet_expand bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room cacheTag start x z x ev rec ws kb sel site args p ls rt r
Cs Root Here Mx Fr Gap Enter Body Fl Before After
(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))as(_ & Next).
assert(Empty:preserves_regions e x ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(expand_create_bundle cacheTag sel ws kb start e x z site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf
Before After Cs Root Here Mx Fr Gap Clear
(conj(conj(conj(conj Empty Cell)(conj Bundle Snap))(conj Buf Ga))Words) Enter Body Fl)
as(((Watch & Pin & Step) & Placed) & Rec).
exact(conj(conj(conj Watch(conj Pin(conj Step(delay_here Reg z (mapped_preserved _ _ _ _ Body Mx)(Next Live)))))Placed)Rec).
Qed.
End TrackCache.
End Qz34ff.
