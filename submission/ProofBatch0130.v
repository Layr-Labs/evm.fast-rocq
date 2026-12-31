From Candidate Require Import ProofBatch0054 ProofBatch0096 ProofBatch0080 ProofBatch0006 ProofBatch0000 ProofBatch0074 ProofBatch0055 ProofBatch0062 ProofBatch0024 ProofBatch0007 ProofBatch0057 ProofBatch0077 ProofBatch0047 ProofBatch0040 ProofBatch0011 ProofBatch0044 ProofBatch0129 ProofBatch0095 ProofBatch0089 ProofBatch0002 ProofBatch0035 ProofBatch0039 ProofBatch0073 ProofBatch0097 ProofBatch0058 ProofBatch0101 ProofBatch0099 ProofBatch0085 ProofBatch0098 ProofBatch0034 ProofBatch0045 ProofBatch0123 ProofBatch0092 ProofBatch0013 ProofBatch0100 ProofBatch0121 ProofBatch0014 ProofBatch0001 ProofBatch0067 ProofBatch0051 ProofBatch0069 ProofBatch0023 ProofBatch0046 ProofBatch0082 ProofBatch0063 ProofBatch0076 ProofBatch0052 ProofBatch0084 ProofBatch0071 ProofBatch0114 ProofBatch0128 ProofBatch0125 ProofBatch0012 ProofBatch0021 ProofBatch0086 ProofBatch0083 ProofBatch0066 ProofBatch0043 ProofBatch0010 ProofBatch0003 ProofBatch0090 ProofBatch0072 ProofBatch0059 ProofBatch0120 ProofBatch0005 ProofBatch0075 ProofBatch0025 ProofBatch0118 ProofBatch0126 ProofBatch0064 ProofBatch0088 ProofBatch0104 ProofBatch0127 ProofBatch0056 ProofBatch0068 ProofBatch0070 ProofBatch0053 ProofBatch0028 ProofBatch0116 ProofBatch0036 ProofBatch0018 ProofBatch0065 ProofBatch0124 ProofBatch0020 ProofBatch0079 ProofBatch0111 ProofBatch0081 ProofBatch0049 ProofBatch0122 ProofBatch0022 ProofBatch0026 ProofBatch0103 ProofBatch0087 ProofBatch0102 ProofBatch0094 ProofBatch0093 ProofBatch0060 ProofBatch0109 ProofBatch0078 ProofBatch0037 ProofBatch0004 ProofBatch0029 ProofBatch0009 ProofBatch0042 ProofBatch0038 ProofBatch0041 ProofBatch0119 ProofBatch0091.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib Require List.
From Galette.HOL.src.coretypes Require option.
Module QcZa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC Qb3 QZ QT QT4 QaE Qiq QQ Qha QQJ Qac QbC QJ Qeq Qcv QjQ Qb8Z Qb0T QaL QUZ Qau QaT Qae QdS QkR Qa0 QcI.
Import ReceiptHistoryRelocationStep Q2r.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem history_relocation_jdel {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb1 s bs tx ->Yb6 s tx -> (forall spec,List.In spec tx_rows ->Ygq s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YZf en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(YeaU clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_relocation_data log s t bs tx msg fence first Early Domain Byte).
- assert(Frame:Yyc s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold Ybz;right;right;right;left;right;split;reflexivity. }
destruct(YVw s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaR z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 32=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(history_relocation_trans log s z t bs tx msg fence first(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame) (history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM z bs tx msg fence first base X Tables RX)as Group.
destruct(Yezu z last bs pl rows n bo arr tx log builder msg fence first transaction_fields storage_outer_row(Yq row)value O(fun b len I=>or_introl I)Group Member Slot M T Eval)as(Post&Saved&_).
+intros _ h r H Bind ReadyR.
destruct Bind as((_&Cell) &_&_).
change(Yj z tx 32=Word(Yq r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(Ya8 z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+split;[exact(YdZ last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p(or_intror I)W).
Qed.
End QcZa.
Module ReceiptHistoryCoveredDestroy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbYE QbZI QbYB QZ QT QbMP QaE QQ Qa9 QE4 Qeq Qab Qaj QaL Qay QbMU Qbx QaT QdS QkR Qa0 QEJ QFw QE2 QbZJ QZL QbZK.
Import ReceiptHistoryRelocationStep QcZZ QcZa.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Theorem history_covered_destroy_storage {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfsb en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_transfer_data log en t bs tx msg fence first Early Domain Byte).
- destruct(YVj en caller(YJq)(strlit "jdel")Y8J bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ynz en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(history_transfer_trans log en caller t bs tx msg fence first _(history_transfer_trans log caller z t bs tx msg fence first _(history_transfer_trans log z last t bs tx msg fence first _(history_transfer_data log last t bs tx msg fence first(f_equal(@Yx F)Exit) (f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit))))).
+exact(history_clear_prefix_effects en caller YJq(strlit "jdel")Y8J bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(history_transfer_data log caller z bs tx msg fence first(f_equal(@Yx F)Entry) (f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
+exact(conj(YgSF en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval) (history_relocation_jdel en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End ReceiptHistoryCoveredDestroy.
Module QcZb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbZL QbZM QZ QT QbMQ QU QaE QQ Qa9 Qac QE4 QJ Qeq Qab Qaj QeP QbMW QbMV QaL QN8 QN Qau Qay Qbx QaT Qae QdS QkR Qa0 QEJ QbZJ QZL.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q2r.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem history_covered_modify_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) -> (forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yj z tx 16=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->Yav row=20 ->w2n tx+72<=w2n(Yq row) ->YOB z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec) /\ history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables) (conj(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)) (conj _(conj _(history_transfer_trans log en u v bs tx msg fence first Cov(history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yx5 commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ynz en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YfsT en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(conj(YgSM en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval) (history_relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6g u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y18 en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End QcZb.
Module ReceiptHistoryCoveredTransfer.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbZN QbYB QbZC QT QHn QD4 QU QaE QQ Qa9 Qac QJ Qeq QaL Qdm Qay Qbx QdS QkR Qa0 QEJ QbMY QFw QE2 QbZJ QZL QbZK.
Import ReceiptHistoryRelocationStep QcZb.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Import Parameters.
Theorem history_covered_account_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya en(strlit "addr")address ->YoB tx address ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(history_covered_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yyw en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End ReceiptHistoryCoveredTransfer.
Module QcZc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC QbYE QbYB QgW QbYD QZL Qb3 QXO QZ QT QHZ QHn QU QQw QaE QQ Qha QQJ Qac QbC QJ Qeq Qaj Qcv QjQ QkQ Q1c QaL QUZ Qau QqV QaT Qae QdS QkR Qa0 QcI.
Import ReceiptHistoryRelocationStep Q2r.
Open Scope N_scope.
Import panProps.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Theorem history_created_transfer_jset {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb1 s bs tx ->Yb6 s tx -> (forall spec,List.In spec tx_rows ->Ygq s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->Yci s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzb en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEt jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb1 z bs tx).
{ apply(YfsS s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold Ybz;right;right;right;left;right;split;reflexivity. }
destruct(YVw s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(Yyw en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Ycc s z bs tx msg fence first).
{ intros X RX;refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YgTe z bs tx msg fence first ca account_row stop row(Ycf s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaR z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
split.
{ pose proof(YeWg z last bs pl rows n bo arr tx log builder msg fence first transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi Query MapZ Tab Key Value Eval)as TablesLast.
destruct(YpM z last stop rv MapZ Stop Align Hi Eval)as(_&top&Pt&_&Le).
refine(YG3 s z t tx msg _(YG3 z last t tx msg _(YN3 last t tx msg(f_equal(@Yx F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)))).
+refine(Y7d s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgPB s z bs pl rows n bo arr tx log builder msg fence first hp log YP Tables(proj1 Layout)Ptr Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
+destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(Y7d z last tx msg stop top Stop Pt(proj1 Le)D B(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))_).
exact(YgPC z last bs pl rows n bo arr tx log builder msg fence first account_row _ ca value rv(proj1 Layout)TablesLast Member ltac:(discriminate)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
}
refine(history_relocation_trans log s z t bs tx msg fence first _(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf0T z(Yq row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf0W z last bs tx msg fence first account_row(Yq row)ca value rv O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(YdZ last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End QcZc.
Module QcZd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbZL QbZO QgW Qbi6 QbfI QbfH QbZC QT QD4 QU QaE QQ Qa9 Qac QE4 QJ Qeq Qab Qaj QeP QbMW QbMV QaL QN Qdm Qay Qbx QaT QdS QkR Qa0 QEJ QbMY.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcZc.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem history_created_modify_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya en(strlit "addr")ca ->Yci en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec) /\ history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables) (conj(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)) (conj _(conj _(history_transfer_trans log en u v bs tx msg fence first Cov(history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yx5 commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ynz en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(Ycf en u bs tx msg fence first ca(fun X V=>proj1(proj2 Cov X V))CK)as Held.
destruct(Ygft en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_created_transfer_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6g u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y18 en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Import Parameters.
Theorem history_readable_transfer_commit {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YoB tx sender \/Yci z bs tx msg fence first sender) -> (YoB tx recipient \/Yci z bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\history_transfer_step log z t bs tx msg fence first.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ynz en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\ (YoB tx key \/Yci z bs tx msg fence first key)).
{ destruct(YL7 en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgS1 z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(history_covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact Step.
- destruct(Ygfu z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(New&NewIndexes&NewFloor&NewLinks&Keep&High&Message).
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact(history_created_modify_commit z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run).
Qed.
End QcZd.
Module QcZe.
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
Import QjC QaC Qeq QbZG Qb3 QZM QT QU Qan Qgy QbO QxQ Qai QJ QgS QcOh QnN QY Qbi QaL QaQ QN QG Qbs QyJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem transfer_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDX s bs tx key ->Ya s(strlit "addr")key -> (Yam s bs pl rows n bo arr tx log builder msg fence first/\Yb1 s bs tx) ->forall X,YZ s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yec s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(QbZG.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM(proj2 Ix)Lo)|now left]. }
destruct(Ygl s bs tx key(proj2 Ix)L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yam t bs pl rows n bo arr tx log builder msg fence first/\ YZ t bs tx msg fence first O/\frozen O bs s t).
{ refine(YNH input ctxt initial k(Yh guestFn_get_account)s s t ret(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\ YZ u bs tx msg fence first O/\frozen O bs s u)D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycr u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya3 u v bs tx msg fence first E O A)(frozen_frame O bs s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YJl u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(YtW u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key(YoG s en tx 8 20 key Fr TxKey) (YoG s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End QcZe.
Module QcZf.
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
Import Parameters SourceSemantics.
Import extra.
Import QgW QUl QxL Qbfi Qbf8 QdU QE2 Qb3 QeB QT QD4 QU QcLK Qan QaF Qah Qvg QQ QbO Qac Qai QJ Qab Qaj QY QN Qdm QG Qar Qbs Qae.
Import ReceiptHistoryCoveredTransfer QcZd ReceiptHistoryRelocationStep QcZe QaE Qay QaQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_indexed_commit input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)en ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->history_relocation_step log en t bs tx msg fence first.
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(YX1 input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:YoB tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(history_covered_account_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(history_created_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem history_nonce_word(X:word 64->N->Prop)base len watch input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycv bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YZ s bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory t watch=memory s watch.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time RX Reg Cell JL BL WL WH.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ycc s z bs tx msg fence first/\ memory z watch=memory s watch).
{ intros g z val At E Arg Get.
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Ycf s g _ _ _ _ _ _(Ya3 s g _ _ _ _ _ E)Created). }
pose proof(proj1(proj2 L))as ReadIx.
pose proof(transfer_getter_tracked input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Get ltac:(lia)Floor ca(Yw7 bs tx msg fence first g ca Kg ReadIx)Arg(conj(proj1 L)ReadIx)X(Ya3 s g _ _ _ _ _ E X RX)watch(conj WL(ex_intro _ base(ex_intro _ len(conj Reg Cell)))))as W.
assert(Both:Tables z/\Ycc g z bs tx msg fence first/\ (forall a,YA msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YXe input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(Y0W input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Ycf g z _ _ _ _ _ _ Keep Created).
- split;[|rewrite W,(f_equal memory E:memory g=memory s);reflexivity].
exact(Yfa s g z _ _ _ _ _(Ya3 s g _ _ _ _ _ E)Keep). }
unshelve epose proof(YgfV s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Wz).
pose proof(Ysn z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Ycf z u _ _ _ _ _ _(fun X H=>proj1(Yxq z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(history_indexed_commit input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v D Root Path New Ju A Ku Body)as Keep.
pose proof(proj1(Yxq z u _ _ _ _ _ hp top Frame X(Rz X RX)))as Ru.
rewrite(f_equal memory End:memory t=memory last),(proj2(Keep X Ru)base len Reg(conj JL BL)watch Cell).
rewrite(table_older_words _ _ _ _ Frame watch);[exact Wz|].
destruct Live as(h&_&_&_&Ptr&_&_&_&TF&FM&Msg&Fit&_).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold Yn in Ptr,Old;rewrite Old in Ptr;injection Ptr as<-.
lia.
Qed.
End QcZf.
Module QcZg.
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
Import QrL QaC QhH QbM Qgf QbW Qat Qeo Qb4b Qdw Qeh Qey QQ QJ Qyr QcF Qaz5 Qvm QVq Qbi QaL QN Qar Qay Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yieu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory t a=memory s a) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->let Live:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw u in Live s ->Live t.
Proof.
intros M Gl Dom Byte W Sub End(_&_&_&TxEnd&Low)Live(Reg&Links).
assert(Keys:forall key,List.In key Yi7 ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by(intros;now rewrite Gl).
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YHg s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YD bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YD bs))by(apply YlJ;lia).
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
split.
2:{ refine(YOt s t bs tx msg fence first hp hp owns(YD bs)64(w2n bs)G H Stop(N.le_refl _)ltac:(right;split;lia) (or_introl Own)_ _ Dom Byte(N.le_refl _) (or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,Ydc s hp owns items ->forall a,YiD bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YA in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yeqk s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YU in Far.
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcF s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(YAc s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yeqe s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yaf false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(YnP _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Yvq s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YA in C;apply W;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Ydn s hp ix b len Ready Seg).
unfold YA in C;apply W;lia.
Qed.
End QcZg.
Module QcZh.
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
Import Qb9G Qbk QYd Qde QT QU QvH QQ Qcv Qadt QrW Qb8e Qbi QN Qar Qau QaT Qae Qa7 QbA Qa0 QcI.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi guestAst.
Import QbNp QbW Qew Qag Qey QcXC Qk9 QcSH QcF Qaz5 Qcu.
  Theorem Yiev {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)r hp key value ret:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yaw s ->Yfv dir(w2n arr+128) (w2n tx)owns s ->warm_binding s msg r ->YaR s hp r ->Yn s hp ->YfwA r hp key ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YbB t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yaw t/\Yfv dir(w2n arr+128) (w2n tx)owns t.
Proof.
intros BsOwn TxOwn FenceOwn M(Group&Catalog)Links Covered Slot Row H Q ArgD Key Val Run.
destruct(YfwB s t bs tx msg fence first r hp key value ret owns BsOwn TxOwn FenceOwn M Group Slot Row H Q ArgD Key Val Run)as(Post&W&_&top&Pt&Grow).
pose proof Group as(h0&old&fresh&warm&L).
change(YHg s bs tx msg fence first h0 old fresh warm owns)in L.
pose proof L as(Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
pose proof(Yde s hp h0 H Ptr)as E;subst h0.
destruct(Yfw9 s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybo s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya8 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
assert(Cold:forall a,YiD bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(q&b&len&Iq&Seg&Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold YA in*;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yq r<>Yq q)by(intro Bad;exact(Yf0A(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base&_&Str&Rep).
destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Yk7 s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run b len a Low Size End(proj1(YfH _ _)Peer b len Seg)Cell). }
pose proof(YDf s t ret M Run)as Names.
assert(Account:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts")).
{ refine(Yap(strlit "bal_accounts")YhK _(setter,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
pose proof(Names(Yaf false)ltac:(cbn;tauto))as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof Covered as(h&parts&records&zones&ix&P&Frozen&Areas).
pose proof(Yde s hp h H P)as Eq;subst h.
split;[split;[exact Post|]|split].
- refine(YiYi s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm(w2n tx)parts records zones ix M Catalog L Cold Pt Grow Account Name Dom Byte Frozen _).
intros b len Pick a C;exact(W b len a(proj1(Areas b len Pick))C).
- exact(YiM7 s t bs tx msg fence first hp top old fresh warm owns L Cold Pt Grow(eq_trans(Names _(or_introl eq_refl))Bs)(eq_trans(Names _(or_intror(or_introl eq_refl)))Ts)Dom Byte Links).
- refine(covered_step dir(w2n arr+128) (w2n tx)owns s t hp top parts records zones ix Covered Frozen M H Pt Grow Dom Byte Account Name _).
intros b len Pick a C;exact(W b len a(proj1(Areas b len Pick))C).
Qed.
End QcZh.
Module QcZi.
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
Import Qlg QaD Qjr QbI0 Qat QZ QT QU QCV Qcq Qaa Qao QaG QQ QbF Qbn Qab Qbv Qbl Qls QN Qau Qc2 QiN Qae QcI Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Import QcZh QcF Qk9 QjV QfR Qcu.
Section Warm.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let Active:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Lemma warm_frame s t:Yl t=Yl s ->Active s ->Active t.
Proof.
intros Same(Reg&Links&Read).
exact(conj(Ygs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg) (conj(Ycb s t Same Links)(Yow _ _ _ _ s t Same Read))).
Qed.
Lemma Yiew(s t:state 64 F)ev r hp addr ret:YH ev ->mapped s ->YE s ev ->Yj s ev 168=Word(Yq r) ->YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yq r) ->w2n Yy<=w2n addr ->w2n addr+Yav r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybs.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s ev 168(Y8(memory s)ev 168)Ev D(Ybs s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(warm_frame fin t(eq_trans EndFrame Inner)).
pose proof(warm_frame s en eq_refl Init)as(Reg&Links&Read0).
exact(Yiev en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r hp addr(n2w 1)rv BsR TxR MsgR Men Reg Links Read0(or_introl S152) (Yid s en hp r eq_refl eq_refl eq_refl Row)Hp(or_introl(or_intror(conj High Fit)))eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma Yiex(s t:state 64 F)ev r hp addr c ret:YH ev ->mapped s ->YE s ev ->Yj s ev 168=Word(Yq r) ->YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yq r) ->w2n Yy<=w2n addr ->w2n addr+Yav r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If YKl Y0M panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(If YKl Y0M panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(warm_frame u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YKl eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydi s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(warm_frame fin u Inner).
exact(Yiew en fin ev r hp addr rv Fr M Ev S168(Yid s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR(warm_frame s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact Init.
Qed.
Lemma Yiey(s t o:state 64 F)root stack ev rec tail l(builder:Qat.builder_region)a b c ck:mapped s ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YB5 ck,s)=(None,t) ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros M Original Name C0 E BsR TxR MsgR Init.
pose proof Original as(N&Ix&LF&LH);pose proof Name as Addr;pose proof C0 as C.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyA s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(warm_frame z t Ft).
exact(Yiex en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(Yid s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR(warm_frame s en eq_refl Init)).
Qed.
End Warm.
End QcZi.
Module QcZj.
Import QYd Qag Qjg Qew QbW.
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
Import QaC QhH QbIP QbNp QDO Qi5 Qb1 QZ QT QEa Qxm Qd8 FirstDirectRows Qww QEI Qao QqW QIv QQ Qa9 Qha Qbb Qax Q68 QaB QJ Qab Qbv QjQ QaL QN Qau SiteTracker Qay Qbx QHD QaT Qae Qaz.
Import QCA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QcZg QcZh QcZi QcXA Qk9 QcF Qcu Qdw Qat QfR.
Lemma Yiez {F}(c t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws dir floor packet bytes(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in 216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfp c fl ev a b ->Ybi c ev msg ->Yal bs tx ->Yam c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) -> (forall x len,YS bs pl rows n bo arr tx log builder fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall p len,sel p len ->owns p len) ->let Active:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)sel s in Active c ->Active t.
Proof.
intros builder Floor M Fr Ev Sk Car Links Order Rx Run Sub Early Journal Incl Active(Rc&Lc&Reads).
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YB3 in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFw c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjL c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhd c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHs c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBG c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(YiU c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWW x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8O x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yhd z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YVR e hp fl ev msg old fresh warm a b _ Wm Gr(YiU z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yq b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;apply active_key_region).
assert(Q:YfwA b hp(YD bs)).
{ right;refine(Yebs hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_&_&_&_&TF&FM&_).
pose proof(proj2 Order)as BT.
rewrite<-Tb in T.
assert(Final:Yl(YcU c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Ie:Active e).
{ destruct(Yieu c e bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes M G1 D1 B1(fun ptr W=>U1 ptr W)Sub Early Journal(conj Rc Lc))as(R&L).
refine(conj R(conj L(YN2 dir tx(w2n arr+128)sel c e M Reads _ D1 B1 _ _ _))).
- intros h H;exists h;split;[exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))G1)H)|lia].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))G1).
- exact(f_equal(fun g=>FLOOKUP g(Yaf false))G1).
- intros p len O Lo Hi x(Lx&_);apply U1;right;lia. }
destruct Ie as(Re0&Le&Read).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(Yiev e u2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns b hp _ _ v2 BsO TxO FenceO Me Re0 Le(YP9 e dir _ _ sel owns Incl Read) (or_intror Field)Tb2 Hp Q T K V Run2)as(Ru&Lu&Cu).
destruct(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u2 _ Final(conj Ru(conj Lu Cu)))as(Rf&Lf&_).
refine(conj Rf(conj Lf(Yow _ _ _ _ u2 _ Final _))).
destruct(YfwB e u2 bs tx msg fence first b hp _ _ v2 owns BsO TxO FenceO Me(proj1 Re0) (or_intror Field)Tb2 Hp Q T K V Run2)as(_&Words&_&top&Pt&Grow).
pose proof(YDf e u2 v2 Me Run2)as Names.
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)sel e u2 Me Read _ Dom Byte _(Names(Yaf false)ltac:(cbn;tauto))_).
- intros h H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;exists top;auto.
- refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_htab_set,e)(proj1 Me)_ _ _ Run2);vm_compute;reflexivity.
- intros p len O _ _ x Cell;exact(Words p len x(Incl p len O)Cell).
Qed.
End QcZj.
Module QcZk.
Import QaC QfR Qat Qab Qoi QlO QCA.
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
Import QhH QbNg Qat QT QU QLG QvH Qww Qnr Qhq QQ Qbb Qac Qj6 Qaf Qaq QbLs QJ QN SiteTracker QG Qay Qaz QanG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Import list.
Import alist.
Import Q2e Q3y Qdw QcF QjV Qcu QdZ QhH Qct QaT Qa0 QbS Qar.
Import alignment.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbV bs tx log bo arr floor.
Lemma Yui(s t:state 64 F):Yl t=Yl s ->G s ->G t.
Proof.
intros Same(R&W);split;[exact(Ygs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same R)|exact(Ycb s t Same W)].
Qed.
Lemma Yif0(s:state 64 F):G s ->Yca 52 owns(YD bs).
Proof.
intros(R&_).
set(key:=YD bs).
assert(Own:owns key 64)by(apply Cover;left;left;apply QhH.active_key_region).
pose proof(proj1 R)as(h&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B key 64 Own)as(_&_&Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
split;[exact Fit|].
assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j&J& ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YA;rewrite(Yov key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem Yif1(start u t:state 64 F)f rest ret:let args:=Yfvv::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->Ya u(strlit "k")(YD bs) ->YbC u log ->G u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site M At Kind Key Names Gu Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y4X _ _ _ _ _ Call))). }
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(proj1(proj1 Gu))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YeV3 u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfvu u f Yfvv rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
destruct(Yui u en eq_refl Gu)as(Reg&Links).
apply(Yui z(empty_locals(set_locals(locals u)z))eq_refl).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qj6.call_child _ _ _ _ _ _ _ Here En))as Visit.
set(spec:=Build_record_table 64 52 56 8).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
assert(Mut:~List.In(record_offset spec)[8;24;40;56])by(vm_compute;intuition discriminate).
destruct Kind as[->| ->].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV5)as ->.
destruct(YfqT false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
destruct(YiY1 en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab(YD bs)val v(path_mapped _ _ _ _ M Visit)Cover Names Bounds Member(N.le_refl _)Slot Mut(Yif0 u Gu)T K V Reg Body Links)as(R&W&_);exact(conj R W).
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV6)as ->.
destruct(YiXz en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab(YD bs)v(path_mapped _ _ _ _ M Visit)Cover Names Bounds Room Member Mut Slot T K Reg Body Links)as(R&W&_);exact(conj R W).
Qed.
End Driver.
End QcZk.
Module QcZl.
Import QaC Qat Qab Qyr Q3p QEP Qbs QcZk QCA.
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
Import QhH Qbw Qbf QaD QbIS QbFM Qex Qat QT QU Qw8 Qd8 QLG QvH Qww Qnr Qhq QQ Qa9 Qbb Qax Qac QId Qj6 QJ QY QN SiteTracker QG Qay Qbx QHD Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Import list.
Import alist.
Import Qdw QcF Qcu QhH QaT QbS.
Import alignment.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbV bs tx log bo arr floor.
Theorem Yif2(start e t:state 64 F)ret:mapped start ->reached QG.entry_call start YBf e ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->sok(params(strlit "set_transient_storage"))e ->YbC e log ->G e ->evaluate(YBf,e)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M0 At(Early&After)KeyGap Sk So Names0 Init Run.
pose proof(proj1(proj1 Init))as R.
pose proof Bounds as(_&JB&BA&AT&_).
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YF0 in Hi;lia).
cbn[YBf Yh guestFn_set_transient_storage body]in Run.
destruct(Yxj YBf e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qhq.lookup_body e _ _ _ _ _ _ _ _ C En1 YeV9)as ->.
destruct(YjL(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YFw(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yda _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb2 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(Own:owns(YD bs)64)by(apply Cover;left;left;apply QhH.active_key_region).
assert(Gx:globals x2=globals e)by exact(eq_trans G2 G1).
assert(N2:YbC x2 log)by(unfold YbC;rewrite Gx;exact Names0).
assert(ScratchRoom:w2n(YD bs)+52<=w2n arr+128)by lia.
assert(R2:G x2).
{ split.
- exact(Yhnw e x2 bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns(YD bs)52 M(proj1 Init) (or_intror(conj eq_refl(conj eq_refl ScratchRoom)))Early ltac:(lia)Own Gx(eq_trans Dom2 D1) (eq_trans B2 B1)W).
- refine(YOt e x2 bs tx msg fence first h h owns(YD bs)64 0 R Hp ltac:(unfold Yn;rewrite Gx;exact Hp) (N.le_refl _) (or_intror(conj Early After)) (or_introl Own)_ _(eq_trans Dom2 D1) (eq_trans B2 B1) (N.le_0_l _) (or_introl eq_refl)_(proj2 Init)).
+now rewrite Gx.
+now rewrite Gx.
+intros a _ _ Away;apply W;lia. }
assert(K2:Ya x2(strlit "k")(YD bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-G ?last=>apply(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t2 last eq_refl)end.
destruct(YfgF _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Yif1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x2 t2(strlit "jdel") []ret M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)K2 N2 R2 Ey).
- pose proof(Yda _ _ _ _ C Ln)as C2.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&AllocRoom&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(AllocRoom Hi);change(w2n(n2w 32:word 64))with 32 in AllocRoom.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeSp _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoO in D.
injection D as<-;injection E as<-;apply YeKY;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yac h(n2w 32)));lia. }
set(top:=Yac h(n2w 32))in*.
assert(G5all:globals x5=globals x2|+ (strlit "heap_ptr",ValWord top))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(Step:table_heap_frame x2 x5 h top).
{ constructor.
- unfold Yn;rewrite Gx;exact Hp.
- unfold Yn;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold top,Yac;apply aligned_align.
- lia.
- apply RestG;discriminate.
- apply RestG;discriminate.
- exact(eq_trans D5 D4').
- exact(eq_trans B5 B4).
- exact Keep. }
assert(R5:G x5).
{ split.
- refine(Yhp x2 x5 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes h top(path_mapped _ _ _ _ M(Yaa _ _ _ _ L2)) (proj1 R2) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Step _ _);apply RestG;discriminate.
- exact(Yut x2 x5 bs tx msg fence first owns h top(proj1(proj1 R2))Step(proj2 R2)). }
assert(N5:YbC x5 log).
{ unfold YbC;rewrite !RestG by discriminate;exact N2. }
assert(K5:Ya x5(strlit "k")(YD bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
lazymatch goal with|-_/\Yaw ?last=>apply(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t4 last eq_refl)end.
exact(Yif1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x5 t4(strlit "jset") [Var Local(strlit "v")]ret M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)K5 N5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Driver.
End QcZl.
Module QcZm.
Import Qat.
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
Import QaC QbIP QbIQ QbIR QT Qxm FirstDirectRows Qww Qao Qhq QaU QqW Qkt QcJe QdI QQ Qa9 Qha Qbb QfH Qac QdH Qaq QJ Qab QjQ QaL QN Qau SiteTracker Qay Qbx QaT Qae.
Import QCA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QcZg QcZj Qk9 QcXA QcZk QcZl QcF Qcu Qdw QbS QlO Qyr Qb4d QeY QaL Qab.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbV bs tx log bo arr floor.
Variable sel:word 64->N->Prop.
Hypothesis Incl:forall b len,sel b len ->owns b len.
Let Read:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=F).
Theorem Yif3(h x z:state 64 F)ev rec kb a b site f args body ls rt r:let builder:=BuilderKeyBuffer buf in mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->Yhxr f=true ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n(YD bs)+64<=w2n arr+128 ->f<>strlit "get_storage" ->qbb h ev rec x ->G x ->Read x ->G z/\Read z.
Proof.
intros builder M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Early OtherFn Bank Rx ReadX.
pose proof Bounds as(Before&JB&BA&AT&AF).
assert(Sub:forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len)by(intros p len O;apply Cover;now left).
assert(RM:Yam x bs pl rows n bo arr tx log builder msg fence first)by(exact(Yet x bs tx msg fence first _ owns(proj1(proj1 Rx))Sub)).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Above:globals z=globals x -> (forall p,w2n arr+128<=w2n p ->memory z p=memory x p) ->Read z).
{ intros Gl Words;refine(YN2 dir tx(w2n arr+128)sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold Yn;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y(Ly&_);apply Words;lia. }
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yaa _ _ _ _ At))as Sx.
unfold Yhxr in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Yxa guestFn_op_sload h x z site args body ls rt r kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(Gl&W).
split;[|apply Above;[exact Gl|intros p LoP;apply W;right;lia]].
rename W into Words;rename KB into Kgap.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0&os&fs&warm0&H&Al&Max&BL&TL&MF0&Fst&Limit&_).
split.
*refine(Yeqm x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n bs) (path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (proj1 Rx)Prefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
*assert(show_fence:w2n fence<=w2n hp0)by lia. refine(YOt x z bs tx msg fence first hp0 hp0 owns hp0 0(w2n bs) (proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror Prefix)_(proj2 Rx)).
-- unfold Yn;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
- apply bool_decide_spec in Other.
assert(Quiet:YeV f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
destruct(YLz(set_locals ls(dec_clock x))z v(YD bs)C Sx ltac:(pose proof(w2n_lt tx);lia)Body)as(Gl&_&_&_&W&_).
split;[exact(Yieu x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes Mx Gl D B W Sub Early Bounds Rx)|].
apply Above;[exact Gl|intros p Low;apply W;right;lia].
+pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YwR)as ->.
pose proof(YVn h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfgA h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
pose proof(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x c eq_refl Rx)as Rc.
destruct(Yiez c z bs pl rows n bo arr tx log buf msg fence first ev fl a' b' v ws dir floor packet bytes owns sel ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(YiU x c fl ev a' b' eq_refl Car)L Order(Yhd x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body Sub Early Bounds Incl(conj(proj1 Rc)(conj(proj2 Rc)(Yow _ _ _ _ x c eq_refl ReadX))))as(R&LinksZ&ReadZ).
exact(conj(conj R LinksZ)ReadZ).
+contradiction.
Qed.
End Driver.
End QcZm.
Module QcZn.
Import Qew Qat.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYz QqN Qag QiP Qao QzK QaE QaU QQ Qir Qaq QJ QAC Qpv QN Qds QG Qae Qak.
Open Scope N_scope.
Import QlU Qkf Qau.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QrL QlO QcZm QcZk QcXA Qk9 Qat QcF Qcu Qae Qab.
Import QPE Q1S QbW.
Section Quiet.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun u:S=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw u.
Let Read:=Yfv dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory).
Definition YEV(x:S):=G x/\Read x.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma Yif4(x y:S):mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yi7 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->YEV x ->YEV y.
Proof.
intros Mx D B Keys W(Rx&C).
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi0K bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
refine(YN2 dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia.
Qed.
Lemma Yif5 x y:mapped x ->YlP x y ->YEV x ->YEV y.
Proof.
intros M(Gl&D&B&W);exact(Yif4 x y M D B ltac:(intros;now rewrite Gl)W).
Qed.
Context(cacheTag:Ygv).
Lemma Yif6(start x t h:S)ev rec ws kb X site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t/\(YEV x ->YEV t).
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After((((R&Sx&Bank&Cell) &Layout&High) &Bf&Ba) &Rx).
split.
- exact(YiUw cacheTag start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r Cs Root Here M Fe Gap Enter Body Fl Before After(conj(conj(conj(conj R(conj Sx(conj Bank Cell)))(conj Layout High))(conj Bf Ba))Rx)).
- assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(Yif4 x t M Dom Be _ Low).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
+exact(K key A).
+refine(Yap(strlit "bal_accounts")YhK _(Ydb,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
+refine(Yap(Yaf false)YhK _(Ydb,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
Qed.
End Quiet.
End QcZn.
Module QcZo.
Import Qb93 Qb94 Qb8s Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qg0 Qau Qa7 Qar Qae Qaa QcJ QbC Qa0 Qde QbA QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju QlK Q5K Qdr QbW QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC QbS QIN QkZ QpU QeJ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q57 Qb4B Qb3k Qb8r QcI.
Theorem Yif7(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf1T s dst key ->Yj s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yq row=dst/\YaR t hp row) /\ registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf1V s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybo s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yf1U s dst key hp item Supported H ltac:(congruence)RR)as(Rdy&JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Yf1S s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy(YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&Origin&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yq item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YV8 t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i&Off&Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yf0o s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yq item))in Same;congruence.
+unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcI parts records zones packet(w2n stop-w2n packet) ->YcI more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yeok s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in*;lia].
Qed.
End QcZo.
Module QcZp.
Import QjQ QgW QdU Qb3 Q70 QfR QcZo Q5v Qbjc Qb94 Qni Qyr Qb96 Qcu.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qau Qa0 Qfq Qae QaC QaT Qa7 QU QQ QT QJ QZ QaP QbW QaE Qiq Qdr Qb3O QcF QZG Qac Qab QjV Qb4H QHZ QHn QkQ QbS Qaa.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem Yif8 {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->(YcL bs key \/Yci s bs tx msg fence first key) -> (forall b len,base b len ->owns b len) ->reg s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Yaw s ->reg t/\Yaw t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
pose proof Ptr as H.
destruct(Yzb entry s tx(proj1 M)At Ts)as(tab&arg&val&_&Slot&Tab&Key&Value).
pose proof(Yyw entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Y0e commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(Yep4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In Ywo tx_rows)by(unfold Ywo,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(L:Yaw en).
{ refine(YOt s en bs tx msg fence first h top owns log YP 0(proj1 R)H Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Entries:Ycc s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/owns b len).
refine(YdZ en bs tx msg fence first both extra(fun b len I=>or_introl I)_).
exact(YW8 s en bs tx msg fence first h top both log(Yrg s bs tx msg fence first extra owns Rt(proj1 R))H Top Al Span Before After(or_intror Jown) (Nm _(or_introl eq_refl))(Nm _(or_intror(or_introl eq_refl)))Dom Byte Write). }
assert(Qen:(YcL bs key \/Yci en bs tx msg fence first key)).
{ destruct Q as[Sep|New];[now left|right;exact(Ycf s en _ _ _ _ _ _ Entries New)]. }
assert(Query:Yf1T en tab key).
{ pose proof(proj1 Ren)as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Te&_).
destruct(proj1(proj2(L bs tx Bs Te))Ywo Member)as(hr&r&Pr&Sr&Tr).
change(Yj en tx 16=Word(Yq r))in Sr.
assert(A:Yq r=tab)by congruence.
exists hr,r;exact(conj Pr(conj A(conj Tr(account_query en bs tx msg fence first owns tab hr r key(proj1 Ren)(proj1(L bs tx Bs Te))Qen Field Pr A Tr)))). }
destruct(Yif7 false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop Ywo tab key val v owns Base Me Ren Member ltac:(cbn;tauto||intuition discriminate)Query Field T K V Exec)as((hi&row&Hp&Address&New) &Rfin&Cells).
split;[exact(Ygs fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
apply(Ycb fin t End).
exact(Yf1a en fin bs tx msg fence first owns false Ywo tab key val v(proj1 Ren)ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)L ltac:(intro FalseEq;discriminate FalseEq)Member Field Me T K V(or_introl Query)Exec).
Qed.
End QcZp.
Module QcZq.
Import QcZp QcWw Qbje Qni QG QY.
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
Import QaC QfR Qat QT QHZ QHn QU Qdw QbS QQ Qac QdZ QJ QaW QEP Q2e QcF QjV QZ7 QNh Qae Qbs Qa0 QEJ Qcu Qab QbLc QbMI Qad.
Open Scope N_scope.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Yif9 input ctxt s0 k en t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)commit en ->let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->(Yca 20 owns key \/YcL bs key) -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbC en log ->YbV bs tx log bo arr floor ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->reg t/\Yaw t.
Proof.
intros D Root base reg Map Key Q Base Room(J&Cap)Geo Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s=>reg s/\Yaw s).
refine(Y1I en t P ret Map Run _ _ _(conj Init Links)).
- intros s z E(R&W);split;[exact(Ygs s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycb s z E W).
- intros s z Ms Data Dom Byte(R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(Yhp s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(Yut s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval(R&W).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzb en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yyw en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ynz en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbC u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct Q as[Q|Sep].
2:{ destruct Geo as(Lo&Hi&Arr&Tx&Floor).
exact(Yif8 en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map At Key(or_introl Sep)Base R Lo ltac:(lia)ltac:(lia)ltac:(lia) (proj1 Names)(proj2 Names)Eval W). }
destruct(YiY1 u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YZg tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YZg;cbn[List.In];tauto)ltac:(unfold YZg;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Ku Value R Eval W)as(Rt&L&Cells).
exact(conj Rt L).
+pose proof(Ynz en u commit clear_storage(or_introl eq_refl)Code At)as Bind.
assert(Names:YbC u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
pose proof(proj1 R)as(h&_&_&_&_&_&_&Gap&_&_&_&_&Bs&Ts&_).
destruct(Ygq0 input ctxt s0 k u clear_storage u bs tx log D(reached_trans _ _ _ _ _ _ Root At)(reached_root _ _)Bs Ts(proj1 Names)Gap)as(Buf&End).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
exact(proj1(history_clear_word u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value(path_mapped _ _ _ _ Map At)Base Room Names Geo Buf ltac:(lia)Yy(or_intror(N.le_refl _))R Eval ltac:(lia)W)).
Qed.
End QcZq.
Module QcZr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3r QcQ Qb3s QSO Qdu QbD Qbf QcY Qaj Qab QJ Qaq QaW Qbm QaU Qgk QQ QG Qaf Qac Qbs Qae QcF QN QT QZH Qb48 QAU QPk QdH Qak Qa2 ProtectedGlobal QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7y.
  Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses(Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).
Theorem YifA(root:prog 64) (Checked:Ye9 Yl5(phrase_tree_check YUO Y9w 7)root=true) (Q:state 64 F->Prop)t rv: (forall s z h top,registered s ->table_heap_frame s z h top -> (memory z=memory s \/(reached root entry(Yh guestFn_acct_empty)s/\ exists v,evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) -> (forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->registered call ->Q call ->Q z/\registered z/\forall a,watch a ->memory z a=memory call a) -> (forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->Q x ->Q z) ->mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->lower<=clock t ->(forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->registered z/\forall a,watch a ->memory z a=memory x a) ->registered entry ->Q entry ->Q t/\registered t/\forall a,watch a ->memory t a=memory entry a.
Proof.
intros FrameQ SetterQ WitnessQ M Run Time Witness Init InitialQ.
set(P:=fun s:state 64 F=>Q s/\registered s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Eq Dom Byte(Observe& (Gr&Cat) &W).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
pose proof Gr as(h&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[exact(FrameQ s z h h(conj Gr Cat)Fr(or_introl Mem)Observe)|].
split;[refine(Yhp s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms(conj Gr Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,Y9w f=true ->reached root entry site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut(Observe&Reg&W).
unfold Y9w in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter||apply bool_decide_spec in Storage.
+destruct(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)as(Obs&R&K).
split;[exact Obs|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "ws_storage_root_of")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbI root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Witness _ call z v(or_intror eq_refl)Root Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ call z v(or_intror eq_refl)Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "acct_empty")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(YbI root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Y28(w2n h)call z _ Mx(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Ev I)as(top&Top&Grow).
destruct(Y27 call z _ Mx(ex_intro _ h(conj Ptr Al))Ev I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YX4 call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbP k _(YbL k 5) (Yh guestFn_acct_empty) (Keys k K)call z _(proj1 Mx)Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame(or_intror(conj Inside(ex_intro _ v Ev)))Observe)|].
split;[refine(Yhp call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite<-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,YUO q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->YaZ r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut(Observe&Reg&W);apply Y2L in Match;subst q.
destruct(Y4F x z r(YJ _ _(proj1 M)_ _ At)Ev Flow)as[v ->].
destruct(Witness _ x z v(or_introl eq_refl)At Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ x z v(or_introl eq_refl)At Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:Yea root entry P root).
{ apply(Y1B root entry P Yl5(phrase_tree_check YUO Y9w 7)root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms(YdA no_reads YhD p Pure s z o(proj1 Ms)Ev)D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(YbI root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(Yeo8 root entry P lower YUO Y9w M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia) (Same x(set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl)))Run I).
Qed.
End Registration.
End QcZr.
Module QcZs.
Import QcF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QbNI QbNK Qbk QYd QbW Qat QlK QeJ Q5K Qde QZ QT QU QbS Qaa QcJ QQ QAt Qbh QbC QpU QaL Qar Qau Qg0 QaT Qae Qa7 QbA Qa0 QbNJ.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem YifB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YbB s bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet(w2n stop-w2n packet) ->YfvA s bs tx dst ->Yfv5 s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YbB t bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet(w2n stop-w2n packet) /\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat)Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YfvC s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Packet&IndexGap).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
- destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(YfvB s bs tx dst old fresh Block Tx Slot)as(front&item&post&ListEq&Di&WhichItem&Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(Yfv7 s hp owns extended item key(fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence)RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Yfv9 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit(Strong item Item WhichItem) (YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
destruct(Replace arrays)as(oldNew&freshNew&NewList&Bind&FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
destruct Packet as((p&size&Cover&L&R) &Sep).
split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep].
Qed.
End QcZs.
Module QcZt.
Import QaU Qaq.
Import List.
Import Qad QbS.
Import ListNotations.
Import Qar QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhl Qdo Qbk QT QU Qb4E QcK QQ Qac QdZ QdH Qb96 QN QaT Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Parameters.
Import QaC QbNI QbNJ Qb94 Qb93 Qat QZ QcZs QcF QaQ Qau QbA Qa0 Qcu Qfj Qcv QXO.
  Lemma YifC {F}(s:state 64 F)bs tx msg fence first owns dst key:YZ s bs tx msg fence first owns ->Yaw s -> (Yj s tx 8=Word dst \/Yj s bs 72=Word dst) ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->Yf1T s dst key.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Links Slots Hi Fit.
destruct(Links bs tx Bs Ts)as(_&Fields&hb&br&Pb&Sb&Rb&Wb).
destruct Slots as[T|B].
- set(spec:=Build_record_table 8 20 24 32).
assert(I:List.In spec tx_rows)by(left;reflexivity).
destruct(Fields spec I)as(h&q&P&S&Tr).
change(Yj s tx 8=Word(Yq q))in S.
rewrite S in T;injection T as<-.
destruct(Ybo s tx tx_rows fresh spec Tx I)as(pre&r&post&Eq& (_&Field) &Width&_).
change(Yj s tx 8=Word(Yq r))in Field.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya8 s hp h r q(proj1(proj1 Gr r In))(proj1 Tr));congruence).
subst r;exists h,q;split;[exact P|split;[reflexivity|split;[exact Tr|left;split;[exact Hi|now rewrite Width]]]].
- rewrite(proj2 Sb)in B;injection B as<-.
exists hb,br;split;[exact Pb|split;[reflexivity|split;[exact Rb|left;split;[exact Hi|now rewrite Wb]]]].
Qed.
Theorem YifD {F} deploy(Source:YWF deploy)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)arg:mapped en ->(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")arg -> (forall(call:state 64 F)dst,YZ call bs tx msg fence first owns ->Yaw call -> (Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Yf1T call dst arg) ->forall site args x body ls rt r z,reached deploy en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YbB call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw call ->Yaw z/\ YbB z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ forall b len a,owns b len ->Qar.YA b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbI deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Yeov deploy en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof Reg as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YEK YV6]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Y44 deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_introl Slot))as Q.
split.
+exact(Yf1a call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+refine(YifB call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns Sub Mx Live _(Yfv6 call owns dst arg Q)Dst Key Val Ev).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as<-;pose proof(Y44 deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_intror Slot))as Q.
split.
+exact(Yf1a call z bs tx msg fence first owns true YaJ dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+exact(YifB call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns Sub Mx Live(or_introl Slot) (Yfv6 call owns dst arg Q)Dst Key Val Ev).
Qed.
End QcZt.
Module QcZu.
Import HostMemory.
Import Qb94 QZ Qad QcZr QcZt Qx1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3q QaC Qat QT QU Qb4E QbS Qan Qah QQ Qac Qai QJ Qyr QcSC Q7y QcF QjA QY QaQ QN QG Qbs Qd2 Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QcGt QcGu.
Section ReadLinks.
Variable deploy:prog 64.
Theorem YifE(Choice:YWF deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key -> (forall(call:state 64 HostMemory.HostMemory)dst,YZ call bs tx msg fence first owns ->Yaw call -> (Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Yf1T call dst key) ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw en ->YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(YifA en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGu.pre_getter_checked])Yaw mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf1J s t bs tx msg fence first h top owns h 0(proj1 Reg)H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
destruct(YifD deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L&R&_).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y2F input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiLj child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y2F input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
Theorem YifF(Choice:YWF deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw en ->YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Hi Fit Init Links.
refine(YifE Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key _ Init Links).
intros call dst R L S;exact(YifC call bs tx msg fence first owns dst key R L S Hi Fit).
Qed.
End ReadLinks.
End QcZu.
Module QcZv.
Import List.
Import ListNotations.
Import QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhl Qbk QT Qb4E QcK QdZ QN QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Parameters.
Import QbNJ Qb94 Qb93 Qat QZ QcZs QcF QaL Qau Qae Qa0 Qcu Qfj QXO.
Import QTX QGC QcZt Qgy Qay Qni.
  Lemma YifG {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first dst key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->w2n(YD bs)+59<=w2n tx -> (Yj s tx 8=Word dst \/Yj s bs 72=Word dst) ->YcL bs key ->Yf1T s dst key.
Proof.
intros R Links Gap Slot Sep.
assert(Key:Yec s bs tx key).
{ destruct Sep as[Low|Hi];[|now left].
exact(YpH s bs pl rows n bo arr tx log builder msg fence first key(Yvx s bs pl rows n bo arr tx log builder msg fence first R Links Gap)Low). }
destruct Key as[(Hi&Fit)|((h&a&H&A&Ra&_&Ka) & (k&b&K&B&Rb&_&Kb))].
- exact(YifC s bs tx msg fence first _ dst key R Links Slot Hi Fit).
- destruct R as(hp&os&fs&ws&P&Al&_).
unfold Yn in H,K;rewrite P in H,K;injection H as<-;injection K as<-.
destruct Slot as[T|T].
+exists hp,a;split;[exact P|split;[pose proof(proj2 A);congruence|]].
exact(conj Ra(Yf1Q true s hp a key Ra Al Ka)).
+exists hp,b;split;[exact P|split;[pose proof(proj2 B);congruence|]].
exact(conj Rb(Yf1Q true s hp b key Rb Al Kb)).
Qed.
End QcZv.
Module Q1G.
Import QU Qx1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qat QT QbS Qan Qah QQ Qac Qai QJ Q3b QYi QY4 QcF QjA QN QG Qd2 Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QgW Qb3 QeY Qct QdZ Qar QY4 QYi QcF QaQ Qcu.
Import alignment.
Lemma YifH {F}(s:state 64 F)bs tx msg fence first addr owns:YZ s bs tx msg fence first owns ->owns addr 24 ->aligned 3 addr ->Yca 20 owns addr.
Proof.
intros(hp&os&fs&wm&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Own Al.
destruct(Bounds addr 24 Own)as(_&_&Hi).
assert(Fit:w2n addr+20<=dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Fit|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
intros a(j&J& ->);exists addr,24;split;[exact Own|].
unfold YA;rewrite(Yov addr 20 j Fit J).
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n addr+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n addr+j)8 ltac:(discriminate));lia.
Qed.
  Theorem YifI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yci en bs tx msg fence first key ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw en ->YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg(Al&_&X&RX&Address) (Reg&Cat)Links.
set(wide:=fun p len=>owns p len \/X p len).
pose proof(YiM en bs tx msg fence first owns X Reg RX)as Both.
pose proof(YifH en bs tx msg fence first key wide Both(or_intror Address)Al)as Query.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(B:wide bs 80)by(left;apply Included;left;left;left;left;auto).
assert(T:wide tx 72)by(left;apply Included;left;left;right;auto).
destruct(YiLm _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p len R=>or_introl(Included p len R)) (ex_intro _ key(conj Arg Query)) (YiLn _(or_intror(or_introl eq_refl))en lower bs tx msg fence first wide key(path_mapped _ _ _ _ M Root)B T Arg Query) (conj Both Cat)Links)as((Rt&Ct) &Lt).
exact(conj(conj(Yet mid bs tx msg fence first owns wide Rt(fun p len R=>or_introl R))Ct)Lt).
Qed.
End Q1G.
Module QcZw.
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
Import QaC QfR QbW Qat QZ QT QHZ QHn QU QZG QbS Qaa QaE QQ Qac QdZ QJ Qyr Qb96 QcF Qb4H QkQ Qae Qa0 Qcu.
Open Scope N_scope.
Import alignment.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem YifJ {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->reg s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Yaw s ->Yaw t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
destruct(Yzb entry s tx(proj1 M)At Ts)as(tab&arg&val&_&Slot&Tab&Key&Value).
pose proof(Yyw entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Y0e commit entry s t h log tab key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(Yep4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In Ywo tx_rows)by(unfold Ywo,tx_rows;cbn[List.In];tauto).
apply(Ycb fin t End).
refine(Yf1b en fin bs tx msg fence first owns false Ywo tab key val v(proj1 Ren)ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)_ ltac:(intro FalseEq;discriminate FalseEq)Member Field(path_mapped _ _ _ _ M Visit)T K V(proj1 Q)(proj2 Q)Exec).
refine(YOt s en bs tx msg fence first h top owns log YP 0(proj1 R)Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia.
Qed.
End QcZw.
Module QcZx.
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
Import QaC QfR Qat QZ QT QU QZG Q2g QbS QaE QQ Qac QdZ QJ Qab Qaj QEP QcZw Q5v QcF QjV QNh Qae Qbs QEJ Qcu Qv4.
Open Scope N_scope.
Import alignment.
Import panLang.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem YifK {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->Yaw en ->commit_rows t tx fence/\reg t/\Yaw t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo J Cap Init Rows Run Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence/\reg s/\Yaw s).
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yl z)tx fence);now rewrite E|split].
- exact(Ygs s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(Ycb s z E W). }
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((S&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YEh s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YWB s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem].
- refine(Yhp s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(Yut s z bs tx msg fence first owns h h(proj1 R)Fr W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ynz en u commit jset(or_introl eq_refl)Code Visit)as Bind.
destruct(YepM en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
exact(YifJ en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])Eval W).
- pose proof(YRh u v value Mu(YemK u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y1I en t P ret Map Run Lift Same Writers(conj Rows(conj Init Links))).
Qed.
End QcZx.
Module QcZy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q7y QcF QaQ Q2C Qb4D QYd QdZ QaC QbS Qat Qac QQ Qhl Qdo Qyk QaT Qbk Qa0 QJ Qaf QY Qaq QU QN QT Qar QdH Qak QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qb3i QCc Qjs QcB Qav Qb4E QcZt.
Local Abbreviation optional_body:=(Yh guestFn_get_account_optional).
Lemma YifL {F}(en u:state 64 F)key actual:code en=Yi ->Ya en(strlit "addr")key ->reached optional_body en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros C Addr At Local;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygd YGd(fun _=>false)YJj Decl Parents optional_body en u setter C ltac:(reflexivity)ltac:(reflexivity)At eq_refl)as(site&x&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaS _ _(proj1 deploy_reads_only)optional_body en site x C ltac:(first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];lazymatch goal with|- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(YenY optional_body en key C ltac:(first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold YenJ in Mark;destruct site;try discriminate Mark;repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;apply andb_true_iff in Mark as(_&Args);apply YcNe in Args;cbn[YN]in Here;destruct Here as[->Eq];rewrite<-Eq,Args in Enter.
all:match type of Enter with context[YnY ?f]=>destruct(YBh x f _ _ _(YJ _ _ C _ _ Visit)Enter)as(_&holder&dst&k& (_&_&_&_&Key&_) &Arg)end;cbn[YV6]in Arg;unfold Ya in*;rewrite Key in Local;rewrite Arg in Word;injection Local as<-;now injection Word.
Qed.
Theorem YifM {F}(s u:state 64 F):code s=Yi ->reached optional_body s setter u ->exists field holder tab key,(field=Qhl.Yti \/field=block_reads) /\ YEK u field holder tab key.
Proof.
intros C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygd YGd(fun _=>false)YJj Decl Parents optional_body s u setter C ltac:(reflexivity)ltac:(reflexivity)At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaS _ _(proj1 deploy_set_sites_checked)optional_body s site caller C ltac:(first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:Ycui args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(Ycui args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold Ycui in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:YcNc ?f ?xs=true|- _=>rewrite(YcNe f xs H)in Enter;destruct(YBh caller f setter ls rt(YJ _ _ C _ _ Visit)Enter)as(_&h&tab&key&Fields&_);exists f,h,tab,key;auto end.
Qed.
Import QaU Qaq.
Import List.
Import QbS.
Import ListNotations.
Import Qar QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhl Qdo Qbk QT QU Qb4E QcK QQ Qac QdZ QdH Qb96 QN QaT Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import QaC QbNI QbNJ Qb94 Qb93 Qat QZ QcZs QcF QaQ Qau Qa0 Qcu Qfj QXO.
  Theorem YifN {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)arg:mapped en ->(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")arg -> (forall(call:state 64 F)dst,YZ call bs tx msg fence first owns ->Yaw call -> (Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Yf1T call dst arg) ->forall site args x body ls rt r z,reached optional_body en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YbB call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw call ->Yaw z/\ YbB z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ forall b len a,owns b len ->Qar.YA b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbI optional_body en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YifM en call(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof Reg as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YEK YV6]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(YifL en call arg key(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_introl Slot))as Q.
split.
+exact(Yf1a call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+refine(YifB call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns Sub Mx Live _(Yfv6 call owns dst arg Q)Dst Key Val Ev).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as<-;pose proof(YifL en call arg key(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_intror Slot))as Q.
split.
+exact(Yf1a call z bs tx msg fence first owns true YaJ dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+exact(YifB call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns Sub Mx Live(or_introl Slot) (Yfv6 call owns dst arg Q)Dst Key Val Ev).
Qed.
Import HostMemory.
Import Qb94 QZ QcZr QcZt Qx1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3q QaC Qat QT QU Qb4E QbS Qan Qah QaU QQ Qac Qai QdZ Qaq QJ Qyr QcSC Q7y QcF QjA QY QaQ QN QG Qbs Qd2 Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Theorem YifO input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start optional_body en ->reached QG.entry_call start optional_body en ->evaluate(optional_body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key -> (forall(call:state 64 HostMemory.HostMemory)dst,YZ call bs tx msg fence first owns ->Yaw call -> (Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Yf1T call dst key) ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw en ->YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(YifA en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)optional_body ltac:(vm_compute;reflexivity)Yaw mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf1J s t bs tx msg fence first h top owns h 0(proj1 Reg)H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
destruct(YifN en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L&R&_).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y2F input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiLj child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y2F input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
End QcZy.
Module QcZz.
Import QZ Qni Qb94.
Import HostMemory.
Import QU Qx1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qat QT QbS Qan Qai QJ Q3b Q17 QcF QjA QN QG Qay Qd2 Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QgW Qb3 QeY QcF QaQ Qcu.
Import alignment.
Import QTX QcZy QcZv Qb96 QnN.
Theorem YifP input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start(Yh guestFn_get_account_optional)en ->reached QG.entry_call start(Yh guestFn_get_account_optional)en ->evaluate((Yh guestFn_get_account_optional),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YD bs)+59<=w2n tx ->Ya en(strlit "addr")key ->(YcL bs key \/Yci en bs tx msg fence first key) ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw en ->YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Gap Arg Mode(Reg&Cat)Links.
destruct Mode as[Sep|(Al&Low&X&RX&Address)].
- refine(YifO input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg _(conj Reg Cat)Links).
intros x dst R L S;exact(YifG x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key(Yet x bs tx msg fence first _ owns R(fun p len O=>Included p len(or_introl O)))L Gap S Sep).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(YiM en bs tx msg fence first owns X Reg RX)as Both.
assert(Resolve:forall(x:state 64 HostMemory.HostMemory)dst,YZ x bs tx msg fence first wide ->Yaw x -> (Yj x tx 8=Word dst \/Yj x bs 72=Word dst) ->Yf1T x dst key).
{ intros x dst R L S.
pose proof(Yvx x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Yet x bs tx msg fence first _ wide R(fun p len O=>or_introl(Included p len(or_introl O))))L Gap)as Ix.
destruct(YlT x bs tx msg fence first key(conj Al(conj Low(ex_intro _ wide(conj R(or_intror Address))))) (proj2(proj2 Ix)))as(T&B).
apply Yf1Z.
destruct S as[Slot|Slot];[destruct T as(h&q&H& (_&Eq) &Live&_&Q)|destruct B as(h&q&H& (_&Eq) &Live&_&Q)];exists h,q;refine(conj H(conj _(conj Live Q)));congruence. }
destruct(YifO input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p len R=>or_introl(Included p len R))Arg Resolve(conj Both Cat)Links)as((Rt&Ct) &Lt).
exact(conj(conj(Yet mid bs tx msg fence first owns wide Rt(fun p len R=>or_introl R))Ct)Lt).
Qed.
End QcZz.
Module Qca0.
Import List.
Import QbS.
Import ListNotations.
Import QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhl Qbk QT QU Qb4E QcK QQ QdZ Qb96 QN QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Parameters.
Import QaC QbNI QbNJ Qb94 Qb93 Qat QZ QcZs QcF Qau Qa0 Qcu Qfj QXO.
  Import QcZk Qqa Qez QSv QRR QvH.
Section Marks.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Lemma YifQ(s t:state 64 F)key phase:mapped s ->G s ->YdaF phase s tx key ->Ya s(strlit "addr")key ->evaluate(Yd5 8 "addr",s)=(None,t) ->G t.
Proof.
intros M R(hp&item&H&Slot&Row&Size&Phase)Arg Run.
pose proof(proj1(proj1 R))as(h&os&fs&wm&Ptr&Al&_&_&_&_&_&_&_&Ts&_).
pose proof(Yde s hp h H Ptr)as ->.
destruct(YlX s t 8 "addr" tx(Yq item)key(proj1 M)Ts Slot Arg Run)as(en&fin&ret&Dst&Key&Val&Entry&Ev&Exit).
destruct(cross s en Entry R)as(Live&Links).
assert(Mx:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YLw phase s en tx key Entry(ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))as(h0&r&H0& (_&Eq) &Ready&_&K).
pose proof(proj1 Live)as(hw&_&_&_&P&A&_).
pose proof(Yde en h0 hw H0 P)as ->.
assert(S:Yj en tx 8=Word(Yq item))by(rewrite(f_equal(fun z=>Yj z tx 8)Entry:Yj en tx 8=Yj s tx 8);exact(proj2 Slot)).
assert(Q:Yf1T en(Yq item)key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(Yf1Q phase en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- refine(proj1(YifB en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key(n2w 1)ret owns Cover Mx Live _(Yfv6 en owns _ key Q)Dst Key Val Ev)).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact S]].
- exact(Yf1a en fin bs tx msg fence first owns false(Build_record_table 8 20 24 32) (Yq item)key(n2w 1)ret(proj1 Live)ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)S Mx Dst Key Val(or_introl Q)Ev).
Qed.
Lemma YifR(s t:state 64 F)key ret:mapped s ->G s ->YZx s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M R(hp&item&H&Slot&Row&Size&Phase)Arg Run.
pose proof(proj1(proj1 R))as(h&os&fs&wm&Ptr&Al&_&_&_&_&_&_&Bs&_).
destruct(YpK s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(en&fin&v&actual&Entry&Exit&Bind&Dst&Key&Val&Ev).
unfold Ya in Bind,Arg;rewrite Arg in Bind;injection Bind as<-.
destruct(cross s en Entry R)as(Live&Links).
assert(Mx:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YEO s en bs key Entry(ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))as(h0&r&H0& (_&Eq) &Ready&_&K).
pose proof(proj1 Live)as(hw&_&_&_&P&A&_).
pose proof(Yde en h0 hw H0 P)as ->.
assert(S:Yj en bs 72=Word(Yq item))by(rewrite(f_equal(fun z=>Yj z bs 72)Entry:Yj en bs 72=Yj s bs 72);exact(proj2 Slot)).
assert(Q:Yf1T en(Yq item)key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(Yf1Q true en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- exact(proj1(YifB en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key(n2w 1)v owns Cover Mx Live(or_introl S) (Yfv6 en owns _ key Q)Dst Key Val Ev)).
- exact(Yf1a en fin bs tx msg fence first owns true YaJ(Yq item)key(n2w 1)v(proj1 Live)ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)S Mx Dst Key Val(or_introl Q)Ev).
Qed.
End Marks.
End Qca0.
Module Q4w.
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
Import QjC QaC QGC Qb3 QZM QT QU Qan Qgy QbO QxQ Qai QJ QgS QcOh QnN QY Qbi QaL QaQ QN QG Qbs QyJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem history_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDX s bs tx key ->Ya s(strlit "addr")key ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->forall X,YZ s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yec s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YpH s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Ygl s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yam t bs pl rows n bo arr tx log builder msg fence first/\ YZ t bs tx msg fence first O/\frozen O bs s t).
{ refine(YNH input ctxt initial k(Yh guestFn_get_account)s s t ret(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\ YZ u bs tx msg fence first O/\frozen O bs s u)D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycr u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya3 u v bs tx msg fence first E O A)(frozen_frame O bs s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YJl u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(YtW u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key(YoG s en tx 8 20 key Fr TxKey) (YoG s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Q4w.
Module Qca1.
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
Import Qlg QaC QaD Qjr QbI0 QbWl QbNp Qat QZ QT Q70 QU QCV Qcq Qaa Qao QaG QQ QbF QYh Qbn Qab Qbv QjQ Qbl Qls QaQ QN Qar Qau Qc2 QiN Qae QcI Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma YifS {F}(s t:state 64 F)ev r hp addr ret bs tx msg fence first(owns:word 64->N->Prop):YH ev ->mapped s ->YE s ev ->Yj s ev 168=Word(Yq r) ->YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yq r) ->w2n Yy<=w2n addr ->w2n addr+Yav r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YZ s bs tx msg fence first owns ->forall b len x,owns b len ->YA b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybs.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s ev 168(Y8(memory s)ev 168)Ev D(Ybs s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
intros p len x Own Cell.
refine(eq_trans(f_equal(fun z=>memory z x)(eq_trans EndFrame Inner))_).
exact(proj1(proj2(YfwC en fin bs tx msg fence first r hp addr(n2w 1)rv owns BsR TxR MsgR Men(YhI s en bs tx msg fence first owns eq_refl Init) (or_introl S152) (Yid s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall))p len x Own Cell).
Qed.
Lemma YifT {F}(s t:state 64 F)ev r hp addr c ret bs tx msg fence first(owns:word 64->N->Prop):YH ev ->mapped s ->YE s ev ->Yj s ev 168=Word(Yq r) ->YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yq r) ->w2n Yy<=w2n addr ->w2n addr+Yav r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YZ s bs tx msg fence first owns ->forall b len x,owns b len ->YA b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If YKl Y0M panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(If YKl Y0M panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)EndFrame)_).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YKl eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydi s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(eq_trans(f_equal(fun z=>memory z x)Inner)_).
exact(YifS en fin ev r hp addr rv bs tx msg fence first owns Fr M Ev S168(Yid s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR(YhI s en bs tx msg fence first owns eq_refl Init)p len x Own Cell).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;reflexivity.
Qed.
Lemma YifU {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b c ck:mapped s ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YB5 ck,s)=(None,t) ->forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns/\ forall p len x,owns p len ->YA p len x ->memory t x=memory s x.
Proof.
intros M Original Name C0 E owns Rt.
pose proof Original as(N&Ix&LF&LH);pose proof Name as Addr;pose proof C0 as C.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyA s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yrg s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
{ destruct(QbWl.YgLa s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Original Name C0 E owns Rt)as(more&Final&Sub).
exact(YdZ t bs tx msg fence first more owns Sub Final). }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)Ft)_).
exact(YifT en z ev a hp(ev+n2w 240)%w c rv bs tx msg fence first O Fr M Act S168(Yid s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR(YhI s en bs tx msg fence first O eq_refl RO)p len x(or_introl Own)Cell).
Qed.
End Qca1.
Module Qca2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QeR Qjr Qlt Q9p QXJ QbI5 QPE QbI0 Qat QfK QU QkL Qoo Qaw Qan Qaa Qao QcT Qah Qql Qgy QaU Qbm QsP QdN QQ QbO QbF Qfd Qac Qai Qcp QJ Qeq Qab Q4w Qca1 QY QaQ QN QkG QG QKH QyJ Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
  Section Prefix.
Context {F:Type}(origin:state 64 F)(bs tx msg fence first addr:word 64).
Definition read_watch(s:state 64 F):=memory s addr=memory origin addr/\ exists owns,YZ s bs tx msg fence first owns/\QyJ.tracked owns bs addr.
Lemma watch_forward s t:Yfk s t bs tx msg fence first ->memory t addr=memory s addr ->read_watch s ->read_watch t.
Proof.
intros Pass Eq(Prev&owns&R&Low&p&len&O&Cell).
destruct(Pass owns R)as(more&T&Incl);split;[exact(eq_trans Eq Prev)|].
exists more;split;[exact T|split;[exact Low|exists p,len;exact(conj(Incl p len O)Cell)]].
Qed.
Lemma watch_frame x y:Yl y=Yl x ->read_watch x ->read_watch y.
Proof.
intros E;apply watch_forward;[exact(Yvk x x y bs tx msg fence first E ltac:(intros O R;exists O;auto))|].
exact(f_equal(fun z=>memory z addr)E).
Qed.
Lemma watch_operand x y:w2n addr+8<=scratchStart ->YlP x y ->read_watch x ->read_watch y.
Proof.
intros Lim Op;apply watch_forward.
- exact(YW3 x x y bs tx msg fence first Op ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(proj2 Op))addr Lim).
Qed.
Lemma watch_stack stmt s t ev rec fuel r:w2n addr+8<=scratchStart ->Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->Ya6 s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->read_watch s ->read_watch t.
Proof.
intros Lim Static M Fr St Run Flow;apply watch_forward.
- exact(YgLb stmt s s t ev rec fuel r bs tx msg fence first Static M Fr St Run Flow ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(Yt1 stmt s t ev rec fuel r Static M Fr St Run Flow))addr Lim).
Qed.
End Prefix.
Theorem history_account_tail input ctxt s0 k fb T chg(ext:bool)h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxW(panLang.DecCall(if ext then strlit "code" else strlit "a")(YR7 ext)(Yxw ext)[panLang.Var Local(strlit "addr")]T))))) ->Yel(effect_function YcP 3)T=true -> (Yel(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start fb h ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->let Rows:=read_watch h bs tx msg fence first addr in(ext=true ->forall en z v aa ak,reached QG.entry_call start(YB8 ext)en ->lower<=clock z ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YB8 ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya6 z ev rec/\Rows z) ->Rows t.
Proof.
intros D start Shape Ct Ch Root Lim Init Bh Sponge U P Run Good Low Rows Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yfe4 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(watch_operand h bs tx msg fence first addr h t Lim Done Init)|apply(watch_frame h bs tx msg fence first addr l1 t F1)].
pose proof(watch_operand h bs tx msg fence first addr h u1 Lim Keep1 Init)as Rows1.
destruct(Yfe7 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(watch_frame h bs tx msg fence first addr l2 l1 F2).
pose proof(watch_operand h bs tx msg fence first addr u1 u2 Lim Keep2 Rows1)as Rows2.
destruct(Yfe5 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(watch_operand h bs tx msg fence first addr u2 l2 Lim Done Rows2)|apply(watch_frame h bs tx msg fence first addr l3 l2 F3)].
pose proof(watch_operand h bs tx msg fence first addr u2 u3 Lim Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(watch_stack h bs tx msg fence first addr chg u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(watch_stack h bs tx msg fence first addr chg u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWj u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxW u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "c")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Rows5:Rows u5).
{ destruct Rows4 as(K&owns&R&Tr).
destruct(YifU u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(New&Keep).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell);exact(eq_trans(Keep ptr len addr O Cell)K). }
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yit _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxw ext)=Some([(strlit "addr",One)],(YB8 ext,YR7 ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(Yxw ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yin(Yxw ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(watch_frame h bs tx msg fence first addr last l3 Ft).
pose proof(YjV u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(QY.reached_trans _ _ _ _ _ _ Root In)as Site.
assert(RowsE:Rows en)by exact(watch_frame h bs tx msg fence first addr u5 en eq_refl Rows5).
assert(HZ:Ya6 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site ltac:(lia)Ben Kaddr Body RowsE).
- assert(Key:Yec en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygl en bs tx _(YdY u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YPn input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(watch_forward h bs tx msg fence first addr en z _ _ RowsE).
exact(proj1(Y84 input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj1 Ien)) (proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr)).
destruct RowsE as(_&owns&R&Tr).
exact(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Body ltac:(lia)Sponge _(or_introl(or_intror(conj Hi Fit)))Kaddr(proj1(proj2(proj2(proj2 Ben))))owns R addr Tr). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(watch_stack h bs tx msg fence first addr T u6 last ev rec 3 r Lim Ct(path_mapped _ _ _ _ Ms Next)Fr(YiC z u6 ev rec eq_refl(proj1 HZ))Tail Lf(watch_frame h bs tx msg fence first addr z u6 eq_refl(proj2 HZ))).
Qed.
End Qca2.
Module Qca3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qez QaC QhH Qbf QaD QDT QT Q70 QU Qbc QbI1 Qd8 Qbj QQv QtX QQ QcW Qax QYh Qac QbJ Qaj Q9J QjQ Q6h QaL QaQ QN Qar Qay QaT Qak Qa0 Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Theorem history_code_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yf5 s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns/\ forall ptr len a,owns ptr len ->w2n buf+64<=w2n a ->YA ptr len a ->memory t a=memory s a.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yrg s bs tx msg fence first owns _ Rt Prefix).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(YSW s t _ _ _ _ _ _ Rt Data D B)|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSW s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:Yf5 en tx buf)by(apply(Yw0 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(YfeA entry z bs tx msg fence first O(YhI en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Yf5 entry tx buf)by(exact(Yw0 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdZZ entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Yf5 u tx buf)by(exact(Yw0 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Yf3M u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(YhI z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write)as(Imid&_&Keep).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split.
+exact(YdZ t bs tx msg fence first O owns(fun b len I=>or_introl I) (YSW mid t _ _ _ _ _ _ Imid All D B)).
+intros ptr len a Part High Cell.
rewrite(f_equal fst All:memory t=memory mid),(Keep ptr len a(or_introl Part)Cell).
change(memory z a=memory s a).
rewrite(Around a);[exact(f_equal(fun m=>m a)(f_equal fst Before:memory en=memory s))|].
right;unfold YA in Cell;lia.
Qed.
End Qca3.
Module Qca4.
Import List.
Import QbS.
Import ListNotations.
Import Qar QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qhl Qbk QT QU Qb4E QcK QQ QdZ Qb96 QN QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Parameters.
Import QaC QbNI QbNJ Qb94 Qat QZ QcZs QcF Qau Qae QbA Qa0 Qcu Qfj Qcv QXO.
  Theorem YifV {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop)spec: (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped s ->YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw s ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->Yca(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (YbB t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw t) /\ forall b len a,owns b len ->Qar.YA b len a ->memory t a=memory s a.
Proof.
intros Sub M Reg Links Member Off Slot Query Tab K V Run.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(Yf1b s t bs tx msg fence first owns false spec dst key value ret(proj1 Reg)B T Links ltac:(discriminate)Member Slot M Tab K V(proj1 Query)(proj2 Query)Run)as Lt.
assert(Support:Yfv5 s owns dst key).
{ intros hp r P Addr Ready;right.
destruct(proj2 Reg)as(h&parts&records&zones&old&fresh&index&H&_&_&Tx&Group&Strong&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ybo s tx _ _ spec Tx Member)as(xs&q&ys&Eq& (_&Field) &Width&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya8 s h h r q Ready(proj1(proj1 Group q I)));congruence).
subst r;split;[apply Strong;[exact I|right;exists(record_offset spec);auto]|now rewrite Width]. }
destruct(YifB s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret owns Sub M Reg(or_intror(ex_intro _ spec(conj Member(conj Off Slot))))Support Tab K V Run)as(Rt&Keep).
exact(conj(conj Rt Lt)Keep).
Qed.
End Qca4.
Module Qca5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab Qac QT QJ Qp8 Qay Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qhl Qau Qa0 QZ Qa7 QaT QbS QbA QaP.
Import lemmas.
Import Qb7Q QauW Qat Qez.
Import alignment.
Import QcZg Qca4 QcZk Qdw QcF Qcu.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbV bs tx log bo arr floor.
Theorem YifW(s t:state 64 F)rv:let key:=YD bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->G s ->evaluate(body,s)=(Some(panSem.Return rv),t) ->G t.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(Yieu u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_&_&_&E&_);pose proof(w2n_lt tx);lia).
destruct(YeB1 s t key rv M Sk Fit Run)as[(Same&Dom&Byte)|(u&mid&At&K&Gl&D&B&Write&Mark&Final&Dom&Byte)].
- exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte).
- pose proof(Yieu s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h&os&fs&warm&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(YlX u mid 40 "k" tx(Yq q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yq q)).
{ change(Yj(Yl en)tx 40=Word(Yq q));rewrite Entry;exact(proj2 Slot). }
pose proof(Yif0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(YifV en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yq q)key(n2w 1)r owns spec Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done&_).
pose proof(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte).
Qed.
End Lookup.
End Qca5.
Module Qca6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qat QT QU QbI3 Qan Qah QQ QbO Qac Qai QJ Qab QY QN QG Qay Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QcZu Qca5 QcZk Qdw QcF Qcu Qx1 QbS QaC Qd2.
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbV bs tx log bo arr floor.
Theorem YifX input ctxt s0 k ex ef v lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgM start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n(YD bs)+64<=w2n arr+128 ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->G ef.
Proof.
intros D start(out&Init&Path)U P Time Nib Sp Pl Early Addr Hi Fit Run Gex.
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(YifF _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ Path In))) (QY.reached_trans _ _ _ _ _ _ At In)Body ltac:(lia)Room Cover eq_refl Hi Fit(proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof(proj1(proj1 Ge2))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YifW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.
End Lookup.
End Qca6.
Module Qca7.
Import Qaj Qat.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYz Qao QQ QJ QAC Qpv QN Qae.
Open Scope N_scope.
Import QlU Qkf Qau.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QlO QcZm QcZk QcXA Qat QcF Qae Qab.
Import Q1S QbW QcZn QEP Qbs Q0e QvH.
Import alignment.
  Lemma YifY(s x y:S):fresh_step s x ->fresh_step x y ->fresh_step s y.
Proof.
intros(h&mid& [H P A L B T D E W] &K&Sx) (q&top& [Q R Al U B1 T1 D1 E1 W1] &K1&Sy).
pose proof(Yde x mid q P Q)as ->.
exists h,top;split.
- constructor;try assumption;try lia;try congruence.
intros a End;rewrite W1 by lia;exact(W a End).
- split;[intros k Ne;now rewrite K1,K|intros a Bound;now rewrite Sy,Sx].
Qed.
Lemma YifZ(s x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->fresh_step s x ->fresh_step s y.
Proof.
intros G D E(h&top& [H P A L B T D0 E0 W] &K&Sx).
pose proof(f_equal fst G:memory y=memory x)as Mem.
pose proof(f_equal snd G:globals y=globals x)as Gl.
exists h,top;split.
- constructor;[exact H|unfold Yn;now rewrite Gl|exact A|exact L|now rewrite Gl|now rewrite Gl|congruence|congruence|intros;now rewrite Mem,W].
- split;[intros;now rewrite Gl,K|intros;now rewrite Mem,Sx].
Qed.
Section Quiet.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Lemma Yifa(s:S):Reg s ->fresh_step s s.
Proof.
intros((R&_) &_).
pose proof(proj1 R)as(h&os&fs&wm&Ptr&Al&Max&_).
exists h,h;split;[constructor;auto;lia|auto].
Qed.
Lemma Yifb(s t:S):owns packet bytes ->w2n msg+176<=w2n packet ->mapped s ->Reg s ->fresh_step s t ->Reg t.
Proof.
intros Owned Room M((R&Links) &C)(hp&top&Frame&Keys&_).
assert(A:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;discriminate).
assert(I:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by(apply Keys;discriminate).
split.
- split.
+exact(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M R Owned Room Frame A I).
+exact(Yut s t bs tx msg fence first owns hp top(proj1 R)Frame Links).
- destruct Frame as[H T Al Bounds _ _ D B Keep].
pose proof(proj1 R)as(h&os&fs&wm&Ptr&_&_&_&Fit&Fm&Mf&Limit&_).
pose proof(Yde s hp h H Ptr)as ->.
refine(YN2 dir tx(w2n arr+128)sel s t M C _ D B A I _).
+intros q Q;rewrite(Yde s hp q H Q);exists top;exact(conj T(proj1 Bounds)).
+intros b len _ _ End a(_&L);apply Keep;lia.
Qed.
End Quiet.
End Qca7.
Module Qca8.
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
Import QxN Q0e QLm Qat QT QU QDS Qoo QaF Qao Qah QaE QaU QS7 Qtp Q1l Qqe QOQ Q2F Qqf QEZ QQ QbO QbF Qac Qai QJ Qeq QgS Qab Q1F QmM Q4R Q4S QfL Qpv QY QN QG Qak.
Open Scope N_scope.
Import QlU Qkf Qau Qca7 QcZn.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section TrackCache.
Context(cacheTag:Ygv).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Context(sys:S)(lower:N)(ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Index:=(fun x=>YLs x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Definition Yifc:=forall en z v,reached Yz sys ec en ->lower<=clock z ->Index en ->Layout en ->Reg en ->evaluate(ec,en)=(Some(panSem.Return v),z) ->Reg z.
Lemma Yifd input ctxt s0 k ex ef v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Yjn ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->Index ex ->evaluate(Yjn,ex)=(Some(panSem.Return v),ef) ->Layout ex ->Reg ex ->Yifc ->Reg ef.
Proof.
intros D start Sys Visit U P Time Before After Fe Gap Ix(target&Sponge&Order& (RM&Cache&Idx) &Addr&Target)Run Seed Init Code.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in*.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Q:=fun y:S=>rjbL ex ev rec y/\exists z,mapped z/\ Reg z/\ fresh_step z y).
enough(Result:Q ef).
{ destruct Result as(_&z&Mz&Rz&Step).
exact(Yifb bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z ef Owned Room Mz Rz Step). }
refine(Y31 ex ef v Q Mx Run _(fun x H=>proj2(proj2(proj1 H)))_ _).
- intros x y E Dom B(Bx&z&Mz&Rz&Step).
split;[exact(rjbL_data ex x y ev rec E Bx)|].
exists z;exact(conj Mz(conj Rz(YifZ z x y E Dom B Step))).
- intros x y Step(Bx&z&Mz&Rz&Prior).
split;[exact(Yi39 x y ex ev rec Fe Gap Step Bx)|].
exists z;exact(conj Mz(conj Rz(YifY z x y Prior Step))).
- intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached Yjn ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi35 input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(Yp9 ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (YdY ex en _ _ eq_refl Idx)Order eq_refl(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
+exact(conj W(conj Buf(Yg9H input ctxt s0 k lower en z ec _ D U P Re Yi36 Yi37 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
+assert(Rz:Reg z).
{ refine(Code en z val(reached_trans _ _ _ _ _ _ Visit In)ltac:(lia)_(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)_ Body).
*exists target;exact(conj Sponge(conj Order(conj(conj(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (conj(YjB ex en _ _ eq_refl Cache)(YdY ex en _ _ eq_refl Idx))) (conj eq_refl(YCn ex en _ _ _ Target eq_refl eq_refl eq_refl))))).
*exact(Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room ex en Mx ltac:(repeat split;reflexivity)Init). }
exists z;exact(conj(YI _ _ _ _ Body Mx)(conj Rz(Yifa bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z Rz))).
Qed.
Lemma Yife input ctxt s0 k ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped sys ->YH ev ->w2n rec+104<=w2n ev ->Yifc ->forall f args x p ls rt rv z, (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached Yz sys p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->Reg x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->Index(set_locals ls(dec_clock x)) ->Reg z.
Proof.
intros D start Site U P Before After Ms Fr Gap Code f args x p ls rt out z Kind Reach Bx Old Rx Enter Eval Good Lz Idx.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=Yi)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
pose proof(Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room x en Men ltac:(repeat split;reflexivity)Rx)as Ren.
destruct Enter as(vs&_&Found&_).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Code en z rv Reach Lz Idx Len Ren Eval).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(Yin(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yifd input ctxt s0 k en z rv ev rec D Site Reach U P Lz Before After Fr Gap(rjbL_data en x en ev rec eq_refl Bx)Idx Eval Len Ren Code).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(Yi38 en z ex C Eval).
Qed.
End TrackCache.
End Qca8.
Module Qca9.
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
Import QjC QxN QaC Qjr QbYV Qc20 Qb3 Qat QT QU QbI3 Qan Qah QSv QRR Qgy QtX QQ QbO Qa9 Qac Qai QJ Qeq QgS Qab Qca2 Qca3 QY QaL QaQ QN QG Qay Qak QyJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem history_lookup_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yec s bs tx key ->Ya s(strlit "addr")key ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->forall X,YZ s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct(Ygl s bs tx key(proj2(proj2 Ix))Query)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
}
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
Theorem history_ext_lookup input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall origin addr,w2n(YD bs)+64<=w2n addr ->read_watch origin bs tx msg fence first addr ex ->read_watch origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run origin addr Above Watch.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb1 en bs tx)by exact(YdY ex en _ _ eq_refl Idx).
assert(Key:Yec en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YLw true ex en tx target eq_refl A)(YEO ex en bs target eq_refl B)). }
destruct(Ygl en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhO5(fun _ _=>True)input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front&owns&R&Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_lookup_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Key Kaddr(conj RMen(conj(YjB ex en _ _ eq_refl C)Idxen))owns R addr Tr)as Kept.
destruct(Y7y input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame origin bs tx msg fence first addr last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Yf5 en2 tx(YD bs))by exact(YjB u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
destruct(Keep owns(Ya3 z en2 bs tx msg fence first eq_refl owns Rz))as(R2&Words).
apply(watch_frame origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(watch_frame origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End Qca9.
Module QcaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qat QT QU QbI3 Qan Qah QSv QRR QQ QbO Qac Qai QJ Qab QY QN QG Qay Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qca5 QcZk Qdw QcF Qcu Qx1 QbS QaC Qd2 Qca6 Qca8 QcZn Qca9 QcXA Qkf QOQ QaF Qae QfL Qag Qew QbW Qcr Qau.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbV bs tx log bo arr floor.
Definition Yiff(start:S)lower:=forall en z v target,YgM start(Yh guestFn_get_account)en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),z) ->lower<=clock z ->Ya en(strlit "addr")target ->YdaF true en tx target ->YZx en bs target ->G en ->G z.
Lemma Yifg input ctxt s0 k ex ef v lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgM start(Yh guestFn_ext_code_of)ex ->lower<=clock ef ->w2n(YD bs)+64<=w2n arr+128 ->Ya ex(strlit "addr")target ->YdaF true ex tx target ->YZx ex bs target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->Yiff start lower ->G ef.
Proof.
intros D start(out&Init&Path)Time Early Addr TKey BKey Run Gex Getter.
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(Getter en z v1 target(ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ Path In)))Body ltac:(lia)eq_refl(YLw true ex en tx target eq_refl TKey) (YEO ex en bs target eq_refl BKey)Gen)as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof(proj1(proj1 Ge2))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YifW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.
Theorem Yifh input ctxt s0 k lower sys(sel:word 64->N->Prop)cacheTag workspace kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgM start Yz sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bs<=w2n arr+128 ->w2n(YD bs)+64<=w2n arr+128 -> (forall p len,sel p len ->owns p len) ->Yiff start lower ->Yifc cacheTag bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel sys lower workspace kb X.
Proof.
intros D start(out&Init&Path)U P Nib Sp Pl Low Early Sub Getter ex ef v Reach Time(target&Sponge&Order& (RM&Cache&Idx) &Addr&Lookup)_(Reg&Covered)Run.
assert(Origin:YgM start(Yh guestFn_ext_code_of)ex)by(exists out;exact(conj Init(QY.reached_trans _ _ _ _ _ _ Path Reach))).
pose proof(QY.reached_trans _ _ _ _ _ _ Init(QY.reached_trans _ _ _ _ _ _ Path Reach))as At.
split.
- destruct Lookup as[(Hi&Fit)|(T&B)].
+exact(YifX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds input ctxt s0 k ex ef v lower target D Origin U P Time Nib Sp Pl Early Addr Hi Fit Run Reg).
+exact(Yifg input ctxt s0 k ex ef v lower target D Origin Time Early Addr T B Run Reg Getter).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)sel ex ef Mx Covered _ Dom Byte _ _ _).
+intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(YhV(Yh guestFn_ext_code_of)ex ef(w2n hp)_(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
+refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_ext_code_of,ex)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yap(Yaf false)YhK _(Yh guestFn_ext_code_of,ex)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+intros p len O Above _ q Cell.
destruct Cell as(L&H).
refine(proj1(history_ext_lookup input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target D At U P Time Sponge RM Cache Idx Order Addr Lookup Run ex q ltac:(lia)_)).
split;[reflexivity|exists owns;split;[exact(proj1(proj1 Reg))|]].
split;[lia|exists p,len;exact(conj(Sub p len O)(conj L H))].
Qed.
End Lookup.
End QcaA.
Module QcaB.
Import QaT QeY QgS.
Import HostMemory.
Import QcZr Qx1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3q QaC Qat QT QU QbS Qan Qah QQ Qac Qai QJ QcSC Q7y QcF QjA QY QN QG Qbs Qd2 Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qca0 QcZk QRR QSv Q0Z QaL Qod QQb Qez QaD QjH Qab QbO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation tail:=(YnA opt).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem Yifi input ctxt s0 k lower(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start opt s ->evaluate(opt,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya s(strlit "addr")key ->YdaF true s tx key ->YZx s bs key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Origin Run Time Addr Phase Block R.
pose proof Origin as(out&Init&Path).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root opt s)as Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
set(builder:=BuilderKeyBuffer buf)in*.
assert(Tables:Yam s bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yet s bs tx msg fence first _ owns(proj1(proj1 R)) (fun b len W=>Cover b len(or_introl W))). }
pose proof Run as Whole.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yd5 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
pose proof(YifQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover s u key true Ms R Phase Addr Mark)as Gu.
destruct(YdaG true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(YdaC s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Tables Block(or_introl eq_refl)Ms Addr Mark)as BlockU.
assert(AtTail:reached opt s tail u).
{ exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Ms AtTail)as Mu.
pose proof(YED s u key Addr Mark)as Au.
destruct(YyX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(cross u t Same Gu).
- apply(cross last t Exit).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycr u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YifQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover mark marked key false Mm(cross u mark Entry Gu)(YLw false u mark tx key Entry PhaseU)AddrM MarkM)as Gz.
pose proof(YdaC mark marked bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Rm(YEO u mark bs key Entry BlockU) (or_introl eq_refl)Mm AddrM MarkM)as BlockZ.
pose proof(path_mapped _ _ _ _ Ms AtBlock)as Mz.
destruct(Yqj _ _ marked last key value AtBlock(proj1 Mz) (YED mark marked key AddrM MarkM)Read)as[Frame|(m&z&before&done_&v&AtMark&E&K&Write&Next&_&Witness&Body&End)].
+exact(cross marked last Frame Gz).
+apply(cross done_ last End).
pose proof(YifR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover m z key v(path_mapped _ _ _ _ Ms AtMark) (cross marked m E Gz) (YEO marked m bs key E BlockZ)K Write)as Gm.
destruct(cross z before Next Gm)as(Reg&Links).
destruct(Y2F input ctxt s0 k _ s _ before pl D Origin Witness Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root Witness)as At.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Witness Whole Body))as Cut.
split.
*exact(account_witness_mode false _ input ctxt s0 k before done_ lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib value owns(or_introl eq_refl)Prefix D At Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Body Cut).
*exact(YiLj _ input ctxt s0 k before done_ lower bs tx msg fence first nib value owns(or_introl eq_refl)Prefix D At Bound ltac:(lia)U P(proj1 Reg)Body Cut Links).
Qed.
End Lookup.
End QcaB.
Module QcaC.
Import QcZz QgW Qb3 QdU Qay QaT.
Import HostMemory.
Import QcZr Qx1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qat QT QU QbS Qan Qah QQ Qac Qai QJ Q7y QcF QjA QY QN QG Qbs Qd2 Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qca0 QcZk Qb3 Qez QaD Qab QbO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation tail:=(YnA opt).
Import QcaA QcaB Qte Qdc Qfn Qbw QjC QhD QbB Qaw Qwl QEP.
Import extra.
Import finite_map.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yri YgK panLang.Skip).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem Yifj input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->w2n(YD bs)+59<=w2n tx ->forall s t ret key,YgM start(Yh guestFn_get_account)s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya s(strlit "addr")key ->Ycv bs tx msg fence first s key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room Gap s t ret key(out&Init&Path)Run Time Addr Key R.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite YwG in Visit,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd8 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Tm:G mid).
{ pose proof(cross s en eq_refl R)as Re.
refine(YifP input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid value key D U P Nib Sp Pl Floor Arr _(reached_trans _ _ _ _ _ _ Root Read)Get _ Room Cover Gap _ _(proj1 Re)(proj2 Re)).
- exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm.
- destruct Key as[K|K];[now left|right].
exact(Ycf s en bs tx msg fence first key(Ya3 s en _ _ _ _ _ eq_refl)K). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(YaE empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(cross u t(eq_trans Frame(Yj6 _ _ _ _ End))).
destruct(Yq3 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s YgK b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yri YgK panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg&Links).
pose proof(proj1 Reg)as(hp&os&fs&wm&Ptr&Align&High&L1&L2&L3&L4&L5&_).
destruct(Qwl.returning_empty_account_heap_frame start b u hp Map(Qaw.Yab _ _ _ D) (reached_trans _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia)Empty)as(next&Alloc&Keys).
split.
- refine(Yhp b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next(path_mapped _ _ _ _ Ms At)Reg(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Alloc _ _);apply Keys;cbn;tauto.
- exact(Yut b u bs tx msg fence first owns hp next(proj1 Reg)Alloc Links).
Qed.
End Lookup.
End QcaC.
Module QcaD.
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
Import QxL Qbfa QeB Qat QlR QcLL QcLK QE8 QcLT Qan QaF QbO Qac Qai QJ QcTe QcTq QmM QfL QY QN QG Qay Qez QaC QaD QgW Qb3 QXO QZ QT QU QQ Qab Qaj QjQ Qar Qdm Qau QaT Qae QbA Qa0 QcI Qaz.
Import QcZf ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep QaE QaQ.
Local Opaque evaluate guestAst Yi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yd5 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem history_created_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybw st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->forall X:word 64->N->Prop,YZ s bs tx msg fence first X ->forall ptr len a,X ptr len ->YA ptr len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaE created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YpX in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybo s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yq stored=Yq row)by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=panSem.Word(Yq stored))in Stored;change(Yj s tx 56=panSem.Word(Yq row))in Cell;congruence).
rewrite Val in Slot.
destruct(YlX s mid 56 "addr" tx(Yq row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=panSem.Word(Yq row))by(change(Yj(Yl en)tx 56=panSem.Word(Yq row));rewrite Entry;exact Cell).
pose proof(Yeg s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(Yid s en hp row(f_equal(@memory 64 F)Entry) (f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgTe en bs tx msg fence first addr created_row hp row(Ycf s en bs tx msg fence first addr(Ya3 s en _ _ _ _ _ Entry)Safe)Member eq_refl Ce Pe(proj1 RowE))as Query.
intros X RX ptr0 len0 a Part InA.
pose proof(Ya3 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf0T en(Yq row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yf0W en fin bs tx msg fence first created_row(Yq row)addr(n2w 1)value O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(_&W&_).
change(memory(Yl mid)a=memory(Yl s)a).
rewrite Exit,<-Entry.
exact(W ptr0 len0 a(or_intror Part)InA).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_creation_prelude(X:word 64->N->Prop)base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgJ,s)=(None,z) ->YZ s bs tx msg fence first X ->X base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory z watch=memory s watch.
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre RX Reg W JL BL WL WH.
destruct(YX1 input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)as(_&_&Before&After&_).
destruct(Yi3w s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YoA s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3R input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoA b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Ycf c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoA v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
pose proof(Ya3 s a _ _ _ _ _ A X RX)as RA.
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd).
destruct(YX1 input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)as(Order&Buf&_&_&Cap).
destruct Ta as(Live&Ix&Fields&Links).
destruct(proj2(history_covered_destroy_storage a b bs pl rows n bo arr tx log builder msg fence first ret Ma Live Ix Fields Links Order Buf Before After Ja Cap Del)X RA)as(RB&Saved).
pose proof(Ya3 b c _ _ _ _ _ B X RB)as RC.
pose proof(Ya3 v e _ _ _ _ _ E X(Keep X RC))as RE.
rewrite(f_equal memory F:memory z=memory f).
rewrite(history_nonce_word X base len watch input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia)RE Reg W JL BL WL WH).
rewrite(f_equal memory E:memory e=memory v).
rewrite(history_created_mark c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark X RC base len watch Reg W).
rewrite(f_equal memory B:memory c=memory b),(Saved base len Reg(conj JL BL)watch W).
now rewrite(f_equal memory A:memory a=memory s).
Qed.
End QcaD.
Module QcaE.
Import Qab Qae QaF QcZf QcZn QcXA Qar Qag Qcr Qew Qdm.
Import HostMemory.
Import QcZq Qay Qni Q1G Qb3 QjQ QdU Qx1.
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
Import QaC Qat QT QU Qdw QcGt QbS Qan Qah QQ Qac Qai QdZ QJ QEP QcHH QcF QjA QcGu QY QN QG QEJ QbMY Q2A Qd2 Qcu.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.
Import QcZk QcaC QaQ Qbf8 QTd QgW QbO QbW.
Local Abbreviation increment:=(Yh guestFn_increment_nonce).
  Theorem Yifk input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->YgM start increment en ->reached QG.entry_call start increment en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "addr")key ->Ycv bs tx msg fence first en key ->YbC en log ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->reg en ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->reg t/\Yaw t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor(out&Init&Path)Root Room Sub Arg Key Names Geo GapKey Reg Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Extend:exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\ YZ en bs tx msg fence first wide/\ (Yca 20 wide key \/YcL bs key)).
{ destruct Key as[Sep|(Al&Low&X&RX&Address)].
- exists owns;exact(conj(fun _ _ H=>H)(conj(proj1 Reg)(or_intror Sep))).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(YiM en bs tx msg fence first owns X(proj1 Reg)RX)as Both.
exists wide;exact(conj(fun _ _ H=>or_introl H)(conj Both(or_introl(YifH en bs tx msg fence first key wide Both(or_intror Address)Al)))). }
destruct Extend as(wide&Incl&Both&Query).
assert(Cover:forall b len,base b len ->wide b len)by(intros;apply Incl;now apply Sub).
set(G:=fun x:state 64 HostMemory.HostMemory=>YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yaw x).
assert(Ge:G en)by exact(conj(conj Both(proj2 Reg))Links).
assert(Read:forall g z v,reached increment en getter g ->Yl g=Yl en ->Ya g(strlit "addr")key ->evaluate(getter,g)=(Some(panSem.Return v),z) ->G z).
{ intros g z v At E Addr Get.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Get)as Time.
refine(Yifj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide Cover input ctxt s0 k lower D U P Nib Sponge Bl Floor Arr Room GapKey g z v key(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path At)))Get ltac:(lia)Addr _(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en g E Ge)).
destruct Key as[Sep|Created];[now left|right].
exact(Ycf en g _ _ _ _ _ _(Ya3 en g _ _ _ _ _ E)Created). }
unshelve epose proof(YgfV en t ret key Me Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Addr Get.
destruct(proj1(proj1(Read g z val V E Addr Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Rz&Lz).
pose proof(YI _ _ _ _ Get(path_mapped _ _ _ _ Me Visit))as Mz.
destruct Fresh as[H T Al Span Keys Dom Byte Keep High].
assert(Gu:G u).
{ split;[|exact(Yut z u bs tx msg fence first wide hp top(proj1 Rz)Frame Lz)].
refine(Yhp z u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mz Rz(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Frame _ _);apply Keys;discriminate. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
pose proof(Ymv increment en _ u log(proj1 Me)ltac:(split;vm_compute;reflexivity)At Names)as J.
pose proof(Yif9 input ctxt s0 k u last lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key v D(reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At)A Query Cover Room J Geo(proj1 Gu)Body ltac:(lia) (proj2 Gu))as Final.
destruct(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide last t End Final)as((Tables&Cat) &L).
exact(conj(conj(YdZ t bs tx msg fence first wide owns Incl Tables)Cat)L).
Qed.
Theorem covered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key d(sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->YgM start Yz d ->reached Yz d increment en ->Ybw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "addr")key ->Ycv bs tx msg fence first en key ->YbC en log ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->let Q:=YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns sel in Q en ->Q t.
Proof.
intros D start base U P Nib Sponge Bl Arr Floor(out&Init&Path)Visit Ix Sub Room Cover Arg Key Names Geo Gap Run Time Q(Reg&Covered).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
split.
- exact(Yifk input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key D U P Nib Sponge Bl Arr Floor(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path Visit)))At Room Cover Arg Key Names Geo ltac:(destruct Geo as(BL&LB&BA&AT&AF);lia) (proj1 Reg)Run Time(proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
refine(YN2 dir tx(w2n arr+128)sel en t Ms Covered _ DomT ByteT _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Hptr&_&Max&_).
unfold Yn in Hptr,H0;rewrite Hptr in H0;injection H0 as<-.
destruct(YhV(Yh guestFn_increment_nonce)en t(w2n hp)_(proj1 Ms)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp&Hnew&Span).
exists newhp;exact(conj Hnew(proj1 Span)).
*refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_increment_nonce,en)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*refine(Yap(Yaf false)YhK _(Yh guestFn_increment_nonce,en)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*intros b0 len Own High End watch Cell.
destruct Geo as(BL&LB&BA&AT&AF).
pose proof(proj1(proj1 Reg))as(_&_&_&_&_&_&_&_&TxFence&FenceMsg&_).
refine(history_nonce_word owns b0 len watch input ctxt s0 k d en t key lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret D Root Visit U P Ms Ix Arg Key(proj1 Names)ltac:(lia)Run Time(proj1(proj1 Reg)) (Sub b0 len Own)Cell _ _ _ _);unfold YA in Cell;lia.
Qed.
End QcaE.
Module Q3I.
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
Import QaC QhH QfR Qgf Qat QZ QT QT4 Qdw QbS Qd8 Qaa QQ QYW Qac QaW Qab QEP Q3y Qyr Q3H QcF Q3p QjV QYO Qar Qay QaT Qae Qbs Qa0 QEJ Qcu.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Yifl {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in let key:=YD bs in mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbC en log ->YbV bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->reg t/\Yaw t.
Proof.
intros base reg key Map Base Room(J&Cap)Geo Buf End Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QhH.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yo by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlJ;lia).
set(P:=fun s:state 64 F=>reg s/\Yaw s/\Yj s tx 32=Yj en tx 32).
enough(Result:P t)by exact(conj(proj1 Result)(proj1(proj2 Result))).
refine(Yhnt en t P ret Map Run _ _ _(conj Init(conj Links eq_refl))).
- intros s z E(R&W&Cell);split;[exact(Ygs s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Ycb s z E W)|change(Yj(Yl z)tx 32=Yj en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R&W&Cell).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(Yhp s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(Yut s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yj;rewrite Mem;exact Cell].
- intros b u v value Kind At Eval(R&W&Cell).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ynz en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
+destruct(Yhnx en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|split;[exact(YiY0 en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YA;lia].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(YjL u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yhnw u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
*split.
{ pose proof(proj1 R)as(hp&o&f&w&H&_).
assert(Next:Yn v hp)by(unfold Yn;now rewrite G).
refine(YOt u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
unfold Yj;rewrite Cells;[exact Cell|right;lia].
+destruct(YZf en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yj u tx 32=Word tab)by(now rewrite Cell).
assert(Names:YbC u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(YiXz u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field Tab Arg R Eval W)as(Rt&L&Cells).
split;[exact Rt|split;[exact L|]].
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YA;lia|lia].
Qed.
End Q3I.
Module QcaF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import Qez QaC QfR Qbw QaD Qat QZ QT QU QPz Qb4E QbS QQ Qxw QbRB Qkz Qab Qaj Qb96 QcF QjV QjQ QaQ QN Qau QaT QbA Qa0 Qaz Qcu.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem Yifm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let regular:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->Yeow s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Yaw s ->Yaw t.
Proof.
intros regular reg Base M(Tables&Cat)(key&extra&Local&Group&Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybo s tx _ fresh spec Tx Member)as(pre&stored&post&Rows& (Slot&_)).
change(evaluate(Seq(Yd5 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(Yd5 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid&Mark&Tail);apply YpX in Tail;subst t.
destruct(YlX s mid 56 "addr" tx(Yq stored)key(proj1 M)Ts Slot Local Mark)as(en&fin&value&Dst&K&V&Entry&E&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 56=Word(Yq stored)).
{ change(Yj(Yl en)tx 56=Word(Yq stored));rewrite Entry;exact(proj2 Slot). }
intro Links.
assert(G:YZ en bs tx msg fence first wide).
{ exact(proj1(Ygs s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(L:Yaw en)by exact(Ycb s en Entry Links).
apply(Ycb fin(empty_locals mid)Exit).
exact(Yf1b en fin bs tx msg fence first wide false spec(Yq stored)key(n2w 1)value G ltac:(left;apply Base;left;left;left;left;auto)ltac:(left;apply Base;left;left;right;auto)L ltac:(intro FalseEq;discriminate FalseEq)Member Cell Me Dst K V(proj1 Query)(proj2 Query)E).
Qed.
Theorem Yifn {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:let regular:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun u=>YbB u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->YhnA en bs tx msg fence first owns ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuo(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->Yaw s ->Yaw t.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(YhnE en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key&extra&Field&Gr&Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yj in*;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y5Z s t _ _ Ev)as(pc&ls&sh&v&fin& (args&Actual&Lookup&Tick) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(call:=set_locals ls(dec_clock s))in*.
assert(Reg:reg call)by(exact(Ygs s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:YZ call bs tx msg fence first wide).
{ pose proof Gr as(h&os&fs&ws0&Ptr&A&Max&_).
exact(YF7 s call bs tx msg fence first h h _ Gr Ptr Ptr A(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:Yeow call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(YdZ call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
intro Links.
apply(Ycb fin(set_locals(locals s)fin)eq_refl).
exact(Yifm call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute(Ycb s call eq_refl Links)).
Qed.
End QcaF.
Module QcaG.
Import Qab Qae QaF QcZf QcZn QcXA Qar Qag Qew Qdm.
Import HostMemory.
Import Qay QZ Q1G Qb3 QdU Qx1.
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
Import QaC Qat QT QU Qdw QcGt QbS Qan QQ Qac Qai QJ QcHH QcF QjA QcGu QY QN QG QEJ QbMY Q2A Qd2.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.
Import QcZk QcaC Qbf8 QTd QgW QbO QbW.
Local Abbreviation increment:=(Yh guestFn_increment_nonce).
Import QxL Qbfa QeB Qat QlR QcLL QcLK QE8 QcLT Qan QaF QbO Qac Qai QJ QcTe QcTq QmM QfL QY QN QG Qay QaC QgW Qb3 QZ QT QU QQ Qab Qar Qdm Qau QaT Qae.
Import QcZf ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep.
Local Opaque evaluate guestAst Yi.
Import QcaD QcaE Q3I QcaF QcGm Qb4E Qm1.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yifo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(sel:word 64->N->Prop)m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let base:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->YgM start Yz d ->reached Yz d YgJ s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(YgJ,s)=(None,z) ->let Q:=YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns sel in Q s ->Q z.
Proof.
intros D start builder base U P Nib Sponge Bl Arr(out&Init&Path)Rd DRun Cut M T J Geo Gap Sub Room Cover Cm Cell K Kind Sp Pre Q(Reg&Covered).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof Geo as(BL&LB&BA&AT&AF).
split.
- destruct(Yi3w s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YoA s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3R input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(YoA b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Ycf c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoA v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd).
destruct(YX1 input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)as(_&Buf&_&_&Cap).
pose proof(@Yui HostMemory.HostMemory bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns)as Frame.
pose proof(Frame s a A Reg)as Ga.
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra DRun Del)as TimeA.
pose proof(Yifl a b lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret Ma Cover Room(conj Ja Cap)Geo Buf ltac:(lia) (proj1 Ga)Del ltac:(lia) (proj2 Ga))as Gb.
pose proof(Frame b c B Gb)as Gc.
assert(Key:Yeow c bs tx msg fence first owns).
{ destruct Kc as(Al&_&X&RX&Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(YiM c bs tx msg fence first owns X(proj1(proj1 Gc))RX)as Both.
exists ca,X;exact(conj Addr(conj Both(YifH c bs tx msg fence first ca wide Both(or_intror Address)Al))). }
pose proof(proj1(proj2(YhnU c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv Cover Mc(proj1 Gc)Key Mark)))as Rv.
pose proof(Yifm c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv Cover Mc(proj1 Gc)Key Mark(proj2 Gc))as Lv.
pose proof(Frame v e E(conj Rv Lv))as Ge.
destruct(YX1 input ctxt s0 k d _ e bs pl rows n bo arr tx log builder msg fence first D Root Re(proj1 Te)Je)as(_&_&_&_&CapE).
apply(Frame f z F).
exact(Yifk input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns e f r ca D U P Nib Sponge Bl Arr ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path Re))) (reached_trans _ _ _ _ _ _ Root Re)Room Cover Arg(or_intror Ke) (conj Je CapE)Geo ltac:(lia) (proj1 Ge)Inc ltac:(lia) (proj2 Ge)).
- destruct(evaluate_invariants _ _ _ _ Pre)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)sel s z M Covered _ Dom Byte _ _ _).
+intros h H.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YNG YgJ s z(w2n hp)_(proj1 M)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Pre Logic.I)as(top&Pt&Span).
exists top;exact(conj Pt(proj1 Span)).
+refine(Yap(strlit "bal_accounts")YhK _(YgJ,s)(proj1 M)_ _ _ Pre);vm_compute;reflexivity.
+refine(Yap(Yaf false)YhK _(YgJ,s)(proj1 M)_ _ _ Pre);vm_compute;reflexivity.
+intros b len Own High End watch W.
pose proof(proj1(proj1 Reg))as(_&_&_&_&_&_&_&_&TxFence&FenceMsg&_).
refine(history_creation_prelude owns b len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z D U P Root Rd DRun Cut M T J ltac:(lia)Cm Cell K Kind Sp Pre(proj1(proj1 Reg)) (Sub b len Own)W _ _ _ _);unfold YA in W;lia.
Qed.
End QcaG.
Module QcaH.
Import Qan QaC QbS QcaG QcZn Qk9 QcZk Qdw Qx1 Qd2 Qtk.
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
Import QxL QeB Qat QZ QU QE8 QcLc Qyq QaF Qao Qah QQ QcOY Qac Qai QJ Qab QKJ QcRE QcRF QBc Q6w QcVz QcOZ QmM QBa QfL Qud QY QN QG Qay.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yifp sel ws kb input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ex cell dir floor packet stop owns(chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let base:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->YgM start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywk w msg ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->let Q:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in Q w ->Q last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo Gap Sub Room Cover((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run Q(Reg&Covered).
destruct Under as(out&Init&Route).
pose proof(reached_trans _ _ _ _ _ _ Init Route)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YWS w bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&_&_&_&_&_&Sp&_).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:Yi4J w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi4K msg w last ex(proj1 Mw)Seed Run)as(s&z& (_&Kind&Name) &At&Frame&Pre&Data).
destruct(YoA w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts&Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yj s m 32=panSem.Word ca)by(unfold Yj;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dl&_&ByteLast&_).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz&_&B&_).
assert(Dom:memaddrs last=memaddrs z)by(now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w)).
assert(Byte:be last=be z)by(now rewrite ByteLast,B,(f_equal be Frame:be s=be w)).
assert(Older:forall a,w2n a+8<=scratchStart ->memory last a=memory z a).
{ intros;now rewrite(f_equal fst Data:memory last=memory z). }
assert(Qs:Q s)by exact(conj(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg) (Yow _ _ _ _ w s Frame Covered)).
pose proof(Yifo bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z D U P Nib Sponge Bl Arr(ex_intro _ out(conj Init Route))Path Body Cut Ms Ts Js Geo Gap Sub Room Cover Cms CellS Ks Kind Sps Pre Qs)as Qz.
refine(Yif4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen(Cover _ _(or_intror(conj eq_refl eq_refl)))Room z last(YI _ _ _ _ Pre Ms)Dom Byte _ Older Qz).
intros name _;now rewrite(f_equal snd Data:globals last=globals z).
Qed.
End TrackCache.
End QcaH.
Module QcaI.
Import QcZk QcZn Qk9 Qtk.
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
Import QT Qag QfX Qhj Qcl Qaa QbL Qao QaG QbK QaU QQ QdD QJ Qab QmM QfL Qud Qpv QrL QN QbAl Qlw QzL.
Open Scope N_scope.
Import QlU Qkf Qau.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Start.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Step:=(YEV bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Lemma Yifq(x y:S):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq(G&Reads);split.
- exact(Yui bs pl rows n bo arr tx log buf cell dir lo msg fence first packet stop owns x y Eq G).
- exact(Yow _ _ _ _ x y Eq Reads).
Qed.
Lemma Yifr(s t:S)ev rec ret:mapped s ->empty_word s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yah r ->Step z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YVb _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(Yifq z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yh5 handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yl st));rewrite Hst;change(Yil z(strlit "evm_empty")).
refine(YtF _ en z _ _ _ B);change(empty_word(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Yup st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YMp st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
apply(Yifq u before Res).
exact(Yif4 bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room st u Mst D Byte Keys(fun a Bound=>Words a ltac:(lia)) (Yifq z st Hst(Keep en z _ Site Entry B eq_refl))). }
destruct Pre as(R&Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YK6 _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yo in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(Yifq last t End).
refine(Yif5 bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room before last _(conj G(conj D(conj Byte Low)))Prev).
change(mapped(Yl before)).
destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- rewrite S0;exact(YI _ _ _ _ B Men).
- destruct(Yh5 handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
rewrite Res;apply(YI _ _ _ _ Hand).
change(mapped(Yl handler));rewrite S0;exact(YI _ _ _ _ B Men).
Qed.
End Start.
End QcaI.
Module QcaJ.
Import QbW Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qiq Qey QQ Qab QJ Qar Qae Qad.
Open Scope N_scope.
Import Qa7 QaT.
Import QcXC QcSH Qaz5 QcF QbOW QcXD QcXA QlE QcZn Qat QaC QvH.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yifs(s t:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first(owns:word 64->N->Prop)packet bytes hp top sel:mapped s ->(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs<=w2n arr+128 ->Yn s hp ->YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel t.
Proof.
intros M Sub Floor Ptr0(((Runtime&Cat) &Links) &C0)End Al Grow Keys Dom Byte Mem.
destruct Runtime as(h0&old&fresh&warm&Layout).
pose proof(Yde s hp h0 Ptr0(proj1 Layout))as ->.
change(YHg s bs tx msg fence first hp old fresh warm owns)in Layout.
assert(Lay:YgV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ destruct Layout as(P&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(Sub b k O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(Sub b k O)P0)]. }
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a(YJf s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C) (YtT s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
assert(Low:forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a).
{ pose proof Layout as(_&_&_&_&TF&FM&Top&FH&_);intros;apply Mem;lia. }
pose proof C0 as(h&parts&records&zones&ix&Ptr&Frozen&Span).
pose proof Layout as(H&_&_&_&Fit&_&_&_&Bs&Ts&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Cold:forall a,YiD bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split;[split;[split|]|].
- refine(YiYj s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
- refine(YiYi s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm(w2n tx)parts records zones ix M Cat Layout Cold End(proj1 Grow) (Keys _ _) (Keys _ _)Dom Byte Frozen _).
*cbn;tauto.
*cbn;tauto.
*intros b len P a C;pose proof(Span b len P)as(_&L&Hi).
unfold YA in C;apply Low;lia.
- exact(YiM7 s t bs tx msg fence first hp top old fresh warm owns Layout Cold End(proj1 Grow) (eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
- refine(YN2 dir tx(w2n arr+128)sel s t M C0 _ Dom Byte(Keys _ _) (Keys _ _)_).
+intros h0 P0;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;exists top;exact(conj End(proj1 Grow)).
+cbn;tauto.
+cbn;tauto.
+intros base len Own High Hi watch Cell;apply Low;unfold YA in Cell;lia.
Qed.
End QcaJ.
Module QcaK.
Import QcaJ QcZn QhU Qew QbW QcF QaC Qtk.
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
Import QDI Qbez QxH QFp QbnA Qat Qci Qag Qch Qaw QcK Qan Qao QaG Qah Qcg QgF QQ Qgk QU5 QdD Qaf Qaq QJ QbD QfL Qpv QY QN QG Qkp Qtk.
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
Import QDI QbXE QbXG QxH Qbeu QFp Qbew Qat QT Qag Qch QcK Qjd Qaa Qao Qjt QaG Qah QQ Qac QjS QdD Qaf Qaq QJ QbD QfL Qud Qpv QY QN QG Qkp.
Open Scope N_scope.
Import QlU Qkf Qau.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Section Effects.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YEV bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Lemma Yift input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YE x child ->scratchStart<=w2n floor ->Yhu x child floor ->Reg x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Reg y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgMP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Below.
refine(Y06 input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Below _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yo by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
refine(Yifs x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp top sel Mx Sub Low Ptr Init Stop Align Span _ Dom Byte Keep).
- intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key Yro ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yap _ _ Cl(Yh guestFn_emit_transfer_log,x) (proj1 Mx)Em _ _ Run));apply All;cbn;tauto.
+refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yap(Yaf false)YhK _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
Qed.
Lemma Yifu input ctxt s0 k(p:S)child ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->w2n YG<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p Reg site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Front Le World site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
assert(A:YE x child).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhM)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
destruct(YZV x y(strlit "run_precompile")args YhM ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(SB:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Range:YgD en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yab _ _ _ D)as Base.
assert(Pure:Yg2 YhM=true)by(vm_compute;reflexivity).
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base) (YhM,en)Hit Pure _ _ Run(Y1d r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(W:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)prologue p _ _ Cp eq_refl Visit));exact World. }
refine(Yifs x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp stop sel(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)Sub Low Ptr Init End Align Span _ Dom Byte _).
2:{ intros a Above Below;exact(Ygx4 input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim ltac:(lia)Below Run Flow). }
- intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key Yro ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yap _ _ Cl(YhM,en)C B _ _ Run));apply All;cbn;tauto.
+refine(Yap(strlit "bal_accounts")YhK _(YhM,en)C _ _ _ Run);vm_compute;reflexivity.
+refine(Yap(Yaf false)YhK _(YhM,en)C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Effects.
End QcaK.
Module QcaL.
Import Qtk.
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
Import QnD QC9 QGb QQh QZ QT QbZ Qao Qcd QbI QaE QaU QfJ Qbm Qqf QQ QjG QbF Qac Qaq QJ Qab QmM QcVn QfL Qud QlC QN QG QkI Qas Qa6.
Open Scope N_scope.
Import QlU Qkf Qau QAC QPE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
  Section Registered.
Context(cacheTag:Ygv)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context(G:S->Prop)(Keep:forall x y,mapped x ->YlP x y ->G x ->G y).
Local Abbreviation Q:=(YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\YpO h x ev).
Definition Yifv(x:S):=exists y,mapped y/\YlP y x/\G y.
Lemma Yifw x:mapped x ->G x ->Yifv x.
Proof. intros M H;exists x;refine(conj M(conj _ H));repeat split;reflexivity. Qed.
Lemma Yifx x:Yifv x ->G x.
Proof. intros(y&M&O&H);exact(Keep y x M O H). Qed.
Lemma Yify x z:YlP x z ->Yifv x ->Yifv z.
Proof.
intros(A&B&C&D)(y&M& (E&F&J&W) &H).
exists y;refine(conj M(conj _ H)).
split;[now rewrite A|split;[now rewrite B|split;[now rewrite C|]]].
intros q L;now rewrite D,W.
Qed.
Lemma Yifz f0 pre r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->Y7 h ->Layout h ->G h -> (forall site f args,Ydx Yic f=true ->YN site f args ->forall x p ls rt rv z,reached(Ydz(Yh f0))h site x ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->Q z/\G z) ->evaluate(Ydz(Yh f0),h)=(r,pre) ->YaZ r ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(YiUp h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\Yifv x).
assert(Move:forall x y,Ypk x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(Yvv cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(Yify x y Heap Snap). }
assert(Inv:((Ylk h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y7 pre) /\ record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec) (Yifx _ Snap)Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(YI _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(Yifw z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yifw h M Init)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj(Yifx _ Snap)Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End QcaL.
Module QcaM.
Import QcaK QcaL QcaJ QcZn QcF QaC Qtk.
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
Import QDI Qbez QxH QFp Qat Qag Qch QcK Qan Qao QaG Qah QQ QdD Qaf Qaq QJ QfL Qpv QY QN QG Qkp Qtk.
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
Import QDI QxH Qbeu QFp Qbew Qat QfK QT Qag Qch QcK Qjd Qao Qjt QaG Qah QaU QQ Qac QdH QjS Qzi QdD QbBw Qaf Qaq QJ Qaj QfL Qud Qpv Q0I QY QN QG Qkp.
Open Scope N_scope.
Import QlU Qkf Qau.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Section Effects.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YEV bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma Yig0 input ctxt s0 k(p z:S)child floor lower r ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->scratchStart<=w2n floor ->Yhu p child floor -> (forall w,w2n floor<w2n w ->Yxs p w) ->w2n YG<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->Reg p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Reg t) ->Reg z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Front Le World Init Run Flow Time Move.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:Yel YHj prologue=true)by(vm_compute;reflexivity).
set(Tracked:=Yifv Reg).
assert(Data:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(Yify Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(Yifx Reg(Yif5 bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room))as Force.
refine(Force z(Yu9 prologue p Tracked Data YHj _ Mp _ Check p r z(reached_root _ _)(Yifw Reg p Mp Init)Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(Yifw Reg y(YI _ _ _ _ Body Mx)_).
destruct(Y5F f Name)as[->|[->| ->]].
- exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Yifu bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low input ctxt s0 k p child ws D Root Ev Fr Front Le World site args Here x b ls rt v y At(Force x Prev)Enter Body Good).
- assert(F:Yhu x child floor).
{ apply(Yuq p x child floor Fr Fresh).
intros w Later.
refine(YYL input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YJ _ _(proj1 Mp)_ _ At)as C.
assert(A:YE x child).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcN x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(Yift bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F(Force(set_locals ls(dec_clock x)) (Data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))Body).
Qed.
End Effects.
End QcaM.
Module QcaN.
Import QcZq QcZu QcZv QeY Qay Qni Q1G Qb3 QjQ QdU Qx1.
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
Import QaC Qat QT QU Qdw QcGt QbS Qan Qah QQ Qac Qai QdZ QbC QJ QYi QY4 QEP QcHH QcF QjA QcGu QY QN QG QEJ QbMY Q2A Qd2 Qcu.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.
Theorem Yig1 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->YgM start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->(Yca 20 owns sender \/YcL bs sender) ->(Yca 20 owns recipient \/YcL bs recipient) ->YbC en log ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->reg t/\Yaw t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo GapKey Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ynz en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->YbC u log).
{ intros b u At;destruct Names as(A&B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold Ybz;right;right;right;right;right;auto).
refine((fun result=>conj(proj1 result)(proj1(proj2 result))) (Yhof en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _(fun _=>False)Yaw lower ret _ Me Links Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun _ E=>False_rect _ E)_ Run Cut)).
- intros x z h top _ R Frame Upper W.
exact(Yut x z bs tx msg fence first owns h top(proj1 R)Frame W).
- intros b u v value[->| ->]At Body Time Reg Held.
+assert(O:YgM start getter u).
{ destruct Origin as(o&V&Earlier);exists o;exact(conj V(reached_trans _ _ _ _ _ _ Earlier At)). }
assert(Key:exists key,Ya u(strlit "addr")key/\(Yca 20 owns key \/YcL bs key)).
{ destruct(YPS en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
assert(End:reg v/\Yaw v).
{ destruct Operand as[Query|Sep].
- exact(YiLm _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub(ex_intro _ key(conj Addr Query)) (YiLn _(or_intror(or_introl eq_refl))u lower bs tx msg fence first owns key(path_mapped _ _ _ _ M To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Addr Query)Reg Held).
- refine(YifE _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub Addr _ Reg Held).
intros call dst Rc Lc Slot.
exact(YifG call bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key(Yet call bs tx msg fence first _ owns Rc(fun p len H=>Sub p len(or_introl H)))Lc GapKey Slot Sep). }
exact(conj(proj1 End)(conj(proj2 End)(fun _ E=>False_rect _ E))).
+assert(Key:exists key,Ya u(strlit "addr")key/\(Yca 20 owns key \/YcL bs key)).
{ destruct(YL7 en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
destruct(Yif9 input ctxt s0 k u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value D(reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At)Addr Operand Sub Room(J _ u At)Geo Reg Body Time Held)as(End&L).
exact(conj End(conj L(fun _ E=>False_rect _ E))).
Qed.
Lemma Yig2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->YgM start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->(Yca 20 owns recipient \/YcL bs recipient) ->YbC en log ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->reg t/\Yaw t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QS as[Sep|(Al&Low&X&RX&Address)].
- exact(Yig1 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient(or_intror Sep)QR Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(YiM en bs tx msg fence first owns X(proj1 Init)RX)as Both.
pose proof(YifH en bs tx msg fence first sender wide Both(or_intror Address)Al)as Query.
assert(Other:Yca 20 wide recipient \/YcL bs recipient).
{ destruct QR as[(Fit&Read)|Sep];[left|now right].
split;[exact Fit|intros a W;destruct(Read a W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct(Yig1 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient D U P Nib Sponge Bl Arr Floor Origin Root Room(fun p len H=>or_introl(Sub p len H))Sender Recipient(or_introl Query)Other Names Geo Gap(conj Both(proj2 Init))Run Cut Links)as((Tables&Cat) &L).
exact(conj(conj(YdZ t bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)L).
Qed.
Theorem Yig3 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->YgM start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->Ycv bs tx msg fence first en recipient ->YbC en log ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->reg t/\Yaw t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QR as[Sep|(Al&Low&X&RX&Address)].
- exact(Yig2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS(or_intror Sep)Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(YiM en bs tx msg fence first owns X(proj1 Init)RX)as Both.
pose proof(YifH en bs tx msg fence first recipient wide Both(or_intror Address)Al)as Query.
destruct(Yig2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient D U P Nib Sponge Bl Arr Floor Origin Root Room(fun p len H=>or_introl(Sub p len H))Sender Recipient QS(or_introl Query)Names Geo Gap(conj Both(proj2 Init))Run Cut Links)as((Tables&Cat) &L).
exact(conj(conj(YdZ t bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)L).
Qed.
Theorem Yig4 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->YgM start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->YbC en log ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->reg t/\Yaw t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
exact(Yig3 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS(or_introl QR)Names Geo Gap Init Run Cut Links).
Qed.
End QcaN.
Module QcaO.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QgW QUl Qbfi QE2 Qb3 QT QD4 QU QcK QvH Qan Qah Qvg Qni QaE QQ QbO Qa9 QfH QbMi Qac Qai QdH Qaf QJ QY QN Qar Qdm QG Qay Qbx Qbs Qak QbMY Q2A QcZd QcZe QcOh QaQ.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Theorem history_transfer_word_region(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->YZ en bs tx msg fence first held ->held base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base -> (w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcL bs sender \/Yci en bs tx msg fence first sender) -> (YcL bs recipient \/Yci en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->R fin/\Ycc en fin bs tx msg fence first/\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\Ycc en x bs tx msg fence first/\memory x watch=memory en watch).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YftP en fin P value M(conj Live(conj(fun _ V=>V)eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Own&Word);split.
+exact(Yeg x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+split;[intros X V;exact(proj1(YgPE x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
rewrite(f_equal fst Same:memory y=memory x);exact Word.
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Fields&Links) &Own&Word)Frame Upper _ _;split.
+exact(Ysn x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Fields Links Frame).
+split;[intros X V;exact(proj1(Yxq x y bs tx msg fence first hp top Frame X(Own X V)))|].
destruct Tables as(h&_&_&_&Ptr&_&_&BT&TF&FM&Top&Limit&_).
pose proof(Yde x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame watch);[exact Word|lia].
- intros site args Here x body ls rt r y At(Tables&Own&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeg x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycc en z bs tx msg fence first).
{ intros X V;exact(Ya3 x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcL bs key \/Yci z bs tx msg fence first key)).
{ destruct(YPS en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Ycf en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Ycf en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycc z y bs tx msg fence first/\ forall a,YA msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(YXe input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(Y0W input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New&Keep&Words).
split;[exact New|split;[exact(Yfa en z y _ _ _ _ _ Oz Keep)|]].
assert(Q:YiDX z bs tx key).
{ destruct Safe as[Sep|Cr];[now left|right;exact(YlT z bs tx msg fence first key Cr(proj1(proj2 Tz)))]. }
refine(eq_trans(transfer_getter_tracked input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge key Q Addr(conj(proj1 Tz)(proj1(proj2 Tz)))held(Oz held Input)watch _)Word).
split;[unfold YA in Cell;lia|exists base,len;auto].
- intros u last rv Seen(Ready&Own&Word)Run.
assert(Lift:forall key,YcL bs key \/Yci en bs tx msg fence first key ->YoB tx key \/Yci u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Ycf en u _ _ _ _ _ _ Own K)]. }
destruct(history_readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&_&Keep).
split;[exact New|split].
+intros X V;exact(proj1(Keep X(Own X V))).
+exact(eq_trans(proj2(Keep held(Own held Input))base len Region(conj LogEnd KeyEnd)watch Cell)Word).
Qed.
Theorem history_transfer_word(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->YZ en bs tx msg fence first held ->held base len ->YA base len watch ->w2n log+YP<=w2n base ->w2n(YD bs)+64<=w2n base ->w2n watch+8<=w2n tx ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcL bs sender \/Yci en bs tx msg fence first sender) -> (YcL bs recipient \/Yci en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->R fin/\Ycc en fin bs tx msg fence first/\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd.
exact(history_transfer_word_region held base len watch input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Input Region Cell LogEnd KeyEnd(or_introl WatchEnd)).
Qed.
End QcaO.
Module QcaP.
Import QcaN QcaO QA3 Qan QcaC Qay QgW Qca5 QcZk Qdw QcF Qx1 QbS QaC Qd2 Qca6 Qca8 QcZn QcXA Qae Qar Qag Qew QbW Qcr Qau.
Import asm.
Import Qtk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QCN QdE QgW QKx Qb3 QFw Qgf QeB Qat QZ QT Qag Qaw QcK Qao Qbj QaV QaG Qah Qa8 Qni QaE Qxn Qce Qbg QaU QQ QbO Qa9 Qac Qai Qbn Qdh QdH QdD Qzj Qaf Qaq QsM QJ QHx QY QN Qar Qdm QG Qay Qbx Ql9.
Open Scope N_scope.
Import QlU Qau.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem Yig5 buf cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop)input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=YEV bs pl rows n bo arr tx log buf cell dir floor anchor fence first packet(w2n stop-w2n packet)owns sel in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->YgM start prologue en ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n anchor+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yci en bs tx anchor fence first sender) -> (YcL bs recipient \/Yci en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Step t.
Proof.
intros builder Step D start U P Pro(out&Out&Origin)Nib Sp Pl Bounds Room Cover Sub Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good QdE.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YBH input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YGr input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop0& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QKx.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y33 en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycm en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcN s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeg en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(Yuh en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycc en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
pose proof(YgU en m block tx anchor fence first sender Preserve SR)as Sy.
pose proof(YgU en m block tx anchor fence first recipient Preserve RR)as Ry.
pose proof Bounds as(_&JB&BA&AT&AF).
assert(Gm:Step m).
{ refine(Yif5 block pl rows n bo arr tx j buf cell dir floor anchor fence first packet(w2n stop-w2n packet)owns sel(Cover _ _(or_intror(conj eq_refl eq_refl)))Room en m Me _ Old).
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Gm as(Reg&Covered).
assert(Jm:FLOOKUP(globals m)(strlit "journal")=Some(ValWord j))by now rewrite G.
assert(Cm:FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by now rewrite G.
split.
- exact(Yig3 input ctxt s0 k lower block pl rows n bo arr tx j buf cell dir floor anchor fence first packet stop owns m t v sender recipient D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ Origin Move)))At Room Cover Sender Recipient Sy Ry(conj Jm Cm)Bounds ltac:(lia) (proj1 Reg)Run Time(proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
refine(YN2 dir tx(w2n arr+128)sel m t Ms Covered _ DomT ByteT _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Hptr&_&Max&_).
unfold Yn in Hptr,H0;rewrite Hptr in H0;injection H0 as<-.
destruct(YhV(Yh guestFn_move_ether)m t(w2n hp)_(proj1 Ms)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp&Hnew&Span).
exists newhp;exact(conj Hnew(proj1 Span)).
*refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_move_ether,m)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*refine(Yap(Yaf false)YhK _(Yh guestFn_move_ether,m)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*intros base len Own High End watch Cell.
pose proof(history_transfer_word owns base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient D At(proj1(proj1 Reg)) (Sub base len Own)Cell ltac:(lia)ltac:(lia)ltac:(unfold YA in Cell;lia)Initial U P Run Time ltac:(lia)Sender Recipient Sy Ry Order ltac:(now rewrite G)Before BeforeTx Jm Cm)as(_&_&Keep).
exact Keep.
Qed.
End QcaP.
Module QcaQ.
Import QcaL QUX QNU Qzr Qbp Qtk.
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
Import QnD QC9 QGb QQh QZ QT QbZ Qao Qcd QbI QaE QaU QfJ Qbm Qqf QQ QjG QbF Qac Qaq QJ Qab QmM QcVn QfL Qud QN QG QkI Qas Qa6.
Open Scope N_scope.
Import QlU Qkf Qau QAC QPE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
  Section Registered.
Context(cacheTag:Ygv)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context(G:S->Prop)(Keep:forall x y,mapped x ->YlP x y ->G x ->G y).
Local Abbreviation Q:=(YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\YpO h x ev).
Lemma Yig6 f0 pre r: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->Y7 h ->Layout h ->G h -> (forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->QNU.sender_site site=true) ->forall x p ls rt rv z,reached(before_mark Yb4(Yh f0))h site x ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->Q z/\G z) ->evaluate(before_mark Yb4(Yh f0),h)=(r,pre) ->YaZ r ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(YiUp h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\Yifv G x).
assert(Move:forall x y,Ypk x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(Yvv cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(Yify G x y Heap Snap). }
assert(Inv:((Ylk h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y7 pre) /\ record_words h pre rec).
{ refine(YgXO h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec) (Yifx G Keep _ Snap)Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(YI _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(Yifw G z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yifw G h M Init)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj(Yifx G Keep _ Snap)Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End QcaQ.
Module QcaR.
Import QcaQ QNU Qbp Qzr Q0Q QX4 Qav.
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
Import QT QkW QaF Qcd QfE QbI QaE QaU QQ QbO QjG QbF Qac Qaq QJ Qab Q1S QAC QfL QY QG Qas.
Open Scope N_scope.
Import QlU Qkf Qau QcaL QcZn Qbm QbZ Qqf Qao QZ.
Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yig7(start s h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower:let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->mapped start ->lower<=clock t ->(op=241 \/op=242) ->evaluate(Yh f0,h)=(r,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YaB h ev rec ->Yad h ev ->Y7 h ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let Q:=YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in(forall site f args x p ls rt rv z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") -> (f=strlit "get_account" ->QNU.sender_site site=true) ->reached(before_mark Yb4(Yh f0))h site x ->YN site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->Q z/\G z) ->forall pre result,evaluate(before_mark Yb4(Yh f0),h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(Yig6 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G(Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)f0 pre result ltac:(tauto) (path_mapped _ _ _ _ Ms Hit)Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here Sender x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _(reached_root(Yh f0)h)Visit Here)as(site' &Path&Call).
assert(At:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
- pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(Yif6 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv(proj1 M) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix)as(B&Fwd);exact(conj B(Fwd Reg)).
- pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
assert(Wm:Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaS _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive Visit)as No.
subst f;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Options:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Wm as[W|W];[apply YmZ in W;cbn[Yic List.map List.In]in W;clear -W Ne;intuition congruence|tauto]. }
exact(Wr site f args x p ls rt rv z Options Sender Visit Here(reached_trans _ _ _ _ _ _ Hit At)Ix Reg Enter Body Good(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End QcaR.
Module QcaS.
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
Import QT QkW QaF Qcd QfE QbI QaE QaU QQ QbO QjG QbF Qac Qaq QJ Qab Q1S QAC QfL QlC QY QG Qas.
Open Scope N_scope.
Import QlU Qkf Qau QcaL QcZn Qbm QbZ Qqf Qao QZ.
Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yig8(start s h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower:let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->mapped start ->lower<=clock t ->(op=244 \/op=250) ->evaluate(Yh f0,h)=(r,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YaB h ev rec ->Yad h ev ->Y7 h ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let Q:=YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in(forall site f args x p ls rt rv z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->reached(Ydz(Yh f0))h site x ->YN site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->Q z/\G z) ->forall pre result,evaluate(Ydz(Yh f0),h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(Yifz cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G(Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)f0 pre result Kind(path_mapped _ _ _ _ Ms Hit)Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(YgZ YgO _ _ _ _ _ _ _ _(reached_root(Yh f0)h)Visit Here)as(site' &Path&Call).
assert(At:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply YmZ in Name;cbn[Yic List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
- pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(Yif6 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv(proj1 M) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix)as(B&Fwd);exact(conj B(Fwd Reg)).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence)Visit Here(reached_trans _ _ _ _ _ _ Hit At)Ix Reg Enter Body Good(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End QcaS.
Module QcaT.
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
Import Qjr QbYT Qat QZ QT QU Qcq Qaa QaE QQ QbF Qac Qaq QJ QmG Qls QN Qau SiteTracker Qad.
Import QcVJ Qca1 QfL QbWl QaQ QaC Q70 QjQ QYh Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yig9(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z/\forall base len watch,X base len ->YA base len watch ->memory z watch=memory x watch.
Proof.
intros M B At Here En Run Old.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc&High&Rs&Sep).
destruct(YiU0 o bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run(conj Rs Pl))as((Rnew&Pnew) &_).
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygr o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyA y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj y msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
set(O:=fun b len=>X b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ y bs tx msg fence first O).
{ exact(Yrg y bs tx msg fence first X _(YhI x y bs tx msg fence first X eq_refl Rt)RM). }
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
- split.
+refine(YdZ z bs tx msg fence first O X(fun _ _ H=>or_introl H)_).
exact(YgLY y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR RO).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc(conj High(conj Rnew Sep))))).
- intros base len watch Held Cell.
exact(YifS y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR RO base len watch(or_introl Held)Cell).
Qed.
End Warm.
End QcaT.
Module QcaU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbS8 QZ QT Qp0 Q3j QLX Qcq Qao QaU QsJ QQ QbS7 Qbn QJ Qab Qcv Qls QN Qau QCE Qak Qbmz Qc23 QTq Qca2 Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma launch_warm_watch(o x z:S)q ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt r:mapped x ->YH ev ->Yga x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YGe(set_locals ls(dec_clock x))ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->read_watch o bs tx msg fence first q x ->read_watch o bs tx msg fence first q z.
Proof.
intros Mx Fr Px(addr&Key&Rel)Enter Run Flow Old.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y4D y z ex(proj1 Mx)Run). }
pose proof(YoT x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct(watch_frame o bs tx msg fence first q x y eq_refl Old)as(Eq&X&Rt&LowQ&base&len&Held&Cell).
pose proof(proj1(YhO8 X y z ev rec addr v bs pl rows n bo arr tx log builder msg fence first Fr Mx Py Rel Key Run X Rt))as Post.
split;[|exists X;split;[exact Post|split;[exact LowQ|exists base,len;auto]]].
refine(eq_trans _ Eq).
destruct Py as(_&_& (Act&_) &_&a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyA y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj y msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
destruct Rt as(h&os&fs&ws&Ptr&_&_&_&_&_&_&_&_&_&_&_&Warm&Gr&_&Bounds).
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
inversion Warm as[|spec peer specs peers Pair Rest];subst ws.
pose proof Pair as((_&Slot) &_).
change(Yj y msg 152=Word(Yq peer))in Slot.
assert(I:List.In peer((os++fs)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Same.
pose proof(Ya8 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Same)as Id.
subst peer.
destruct(Bounds base len Held)as(Low&Span&Top).
refine(Ygwe y z ev hp a addr v base len Mx Act(conj(Ycm y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run Low Span Top(proj1(YfH _ _)(proj2(proj1 Gr _ I))_ _ Held)q Cell).
Qed.
End QcaU.
Module QcaV.
Import Qat QvH Qae QcXA QcaT QcZi Qjg Qk9 QcZk QcF QsJ QbYR QbAE Qew Qag QbW Qao.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbS8 QZ QT Qp0 Q3j QLX Qcq Qao QaU QsJ QQ QbS7 QJ Qab Qls QN Qau QCE Qak Qc23 QTq Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Import Qbds QcZh QbNp QcZn QcaU QcI.
Import lemmas.
Section Warm.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation G:=(YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Lemma YigA(x z:S)ev rec args p ls rt r:let builder:=BuilderKeyBuffer buf in owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) -> (forall b len,sel b len ->owns b len) ->mapped x ->YH ev ->Yga x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YGe(set_locals ls(dec_clock x))ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->G x ->G z.
Proof.
intros builder Bs Tx Fence Incl Mx Fr Px Rel0 Enter Run Flow((Reg&Links0) &Rx).
destruct Rel0 as(addr&Key&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y4D y z ex(proj1 Mx)Run). }
pose proof(YoT x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct Py as(_&_& (Act&_) &_&a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyA y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj y msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
assert(WQ:YfwA a hp addr).
{ destruct Rel as(h&P&K).
pose proof(Yde y hp h Hp P)as E;subst h.
destruct(YgcN y hp ev a b Rows')as(Tab&Ord&Cap).
rewrite Ord,Cap,Tab,w2n_n2w,N.mod_small in K.
- left;now rewrite Bytes.
- pose proof(proj1 Row)as(_&_&_&_&_&_&_&End&_).
pose proof(w2n_lt hp);lia. }
pose proof(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl(conj Reg(conj Links0(YP9 x dir _ _ sel owns Incl Rx))))as Init.
destruct(YgPp y z ev a addr v Fr Mx Act S168 Key Run)as[Same|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z Same Init)as(A&B&_).
exact(conj(conj A B)(Yow _ _ _ _ x z Same Rx)).
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y entry Start Init)as(A&B&C).
assert(Me:mapped entry).
{ split;[exact(eq_trans(f_equal(@code 64 _)Start)(proj1 Mx))|exact(eq_trans(f_equal(@memaddrs 64 _)Start)(proj2 Mx))]. }
assert(Slot:Yj entry msg 152=Word(Yq a))by(rewrite<-S152;exact(f_equal(fun x=>Yj x msg 152)Start)).
assert(He:Yn entry hp)by(unfold Yn;rewrite(f_equal(@globals 64 _)Start:globals entry=globals y);exact Hp).
pose proof(Yid y entry hp a(f_equal(@memory 64 _)Start) (f_equal(@memaddrs 64 _)Start) (f_equal(@be 64 _)Start)Row)as Re.
pose proof(Yiev entry fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns a hp addr _ ret Bs Tx Fence Me A B C(or_introl Slot)Re He WQ T K V SetCall)as Post.
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns fin z End Post)as(Az&Bz&_).
refine(conj(conj Az Bz)_).
destruct(YfwB entry fin bs tx msg fence first a hp addr _ ret owns Bs Tx Fence Me(proj1 A) (or_introl Slot)Re He WQ T K V SetCall)as(_&W&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)sel y z Mx(Yow _ _ _ _ x y eq_refl Rx)_ Dom Byte _ _ _).
+intros q H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yf65(Yh guestFn_warm_address)y z hp(Some(panSem.Return v))ltac:(vm_compute;reflexivity)Mx Hp Al Lim Run Logic.I)as(top&Pt&_&Grow&_).
exists top;auto.
+refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yap(Yaf false)YhK _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+intros q len O _ _ u Cell.
rewrite(f_equal(@memory 64 _)End:memory z=memory fin), (W q len u(Incl q len O)Cell).
exact(f_equal(fun t=>memory t u)Start).
Qed.
End Warm.
End QcaV.
Module QcaW.
Import QdY QcaR Qlt Qwd QdU Qb3 QNU Qat Qb1 QZ QT QaF Qaa Qcd QAE QfE QbI QaE QaU Qqe QOQ Qqf QQ QbO QjG QbF Qac QWy QRG Q0Q Qai Qaq QJ Qab Qaj Q1S Q1m Q23 QZm QAC QfL QY QaL QN QG QLi QhX Qas Qah Q0J Qb0 Qay QcaS QcZn QcaV Q1F Qbm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt Qbd5 Qbd7 Qb3 QTq Qat QbS8 Qb1 QZ QT QcLr Q3j QLX QbZ QaF Qaa Qao Qcd QAE QfE QbI QaE QcMB QaU Qqe QOQ Qqf QQ QbO QjG QbF QbS7 Qac Qai Qaq QJ Qab Qaj Q1m QcVo QAC QcRj QcRn QfL QY QaL QN QG QCE QLi QhX Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YigB input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 h ->Y7 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev -> (forall site f args x p ls rt rv z, (f=strlit "get_account" \/op=241/\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (f=strlit "get_account" ->sender_site site=true) ->reached(YeD op)h site x ->YN site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z -> ((f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YLs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->Ycc x z bs tx msg fence first/\Layout z/\G z) ->forall pre result,evaluate(YeD op,h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(YSY input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(Yig7 cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower Site Hit M(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))Op Run Before After Fr Gap(Yey s h ev rec(f_equal(@Yx _)Eq)Ex) (Yed s h ev(f_equal(@Yx _)Eq)Buf)Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty Sender At Here Reach Ix Reg Enter Eval Good Lz.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiVY s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup&Key).
split.
2:{ exact(YigA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv Bs Tx Fence Incl(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_&_&_&_&R).
exact(YiUu cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix). }
assert(Wm:Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Ty as[->|[->|[->|[->|A]]]];try(left;vm_compute;reflexivity);tauto. }
assert(Ne:f<>strlit "extend_memory")by(clear -Ty;intuition congruence).
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiUi x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycc x z bs tx msg fence first/\Layout z/\G z).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yo by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(YqH h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr site f args x p ls rt rv z _ Sender At Here Reach Bx Old Reg Enter Eval Good Lz _).
- destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(YKG f W Ne Nw).
- intro Kind.
refine(YX9 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End QcaW.
Module QcaX.
Import QaT.
Import HostMemory.
Import QcZr.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qat QT QU QbS Qan Qah QQ Qac Qai QJ Q7y QcF QjA QY QN QG Qbs Qd2 Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qca0 QcZk QRR QSv Qez QaD Qab QbO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation tail:=(YnA opt).
Import QcaA QcaB Qte Qdc Qfn Qbw QjC QhD QbB Qaw Qwl QEP.
Import extra.
Import finite_map.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yri YgK panLang.Skip).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem YigC input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->Yiff bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start lower.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room s t ret key(out&Init&Path)Run Time Addr Phase Block R.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite YwG in Visit,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd8 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Tm:G mid).
{ refine(Yifi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover input ctxt s0 k lower en mid key value D U P Nib Sp Pl Floor Arr _ Get _ _(YLw true s en tx key eq_refl Phase)(YEO s en bs key eq_refl Block)(cross s en eq_refl R)).
- exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(YaE empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(cross u t(eq_trans Frame(Yj6 _ _ _ _ End))).
destruct(Yq3 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s YgK b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yri YgK panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg&Links).
pose proof(proj1 Reg)as(hp&os&fs&wm&Ptr&Align&High&L1&L2&L3&L4&L5&_).
destruct(Qwl.returning_empty_account_heap_frame start b u hp Map(Qaw.Yab _ _ _ D) (reached_trans _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia)Empty)as(next&Alloc&Keys).
split.
- refine(Yhp b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next(path_mapped _ _ _ _ Ms At)Reg(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Alloc _ _);apply Keys;cbn;tauto.
- exact(Yut b u bs tx msg fence first owns hp next(proj1 Reg)Alloc Links).
Qed.
End Lookup.
End QcaX.
Module QcaY.
Import Qah Q0J Qb0 Qay QcaS QcZn QcaV Q1F Qbm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt Qbd5 Qbd7 Qb3 QTq Qat QbS8 Qb1 QZ QT QcLr Q3j QLX QbZ QaF Qaa Qao Qcd QAE QfE QbI QaE QcMB QaU Qqe QOQ Qqf QQ QbO QjG QbF QbS7 Qac Qai QJ Qab Qaj Q1m QcVo QAC QcRj QcRn QfL QlC QY QaL QN QG QCE QBB QLi QhX Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YigD input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad h ev ->Y7 h ->Y7 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 -> (forall f args x p ls rt rv z, (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->YLs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->G z) ->forall pre result,evaluate(Ydz(Yh f0),h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:YgC op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(Y9Y input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(Yig8 cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower Site Hit M(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))Op Run Before After Fr Gap(Yey s h ev rec(f_equal(@Yx _)Eq)Ex)Buf Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Reg Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(YiUy s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as(Setup&Key).
split.
2:{ exact(YigA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv Bs Tx Fence Incl(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_&_&_&_&R).
exact(YiUu cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydx Yic f=true/\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiKt input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycc x z bs tx msg fence first/\Layout z/\G z).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yo by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(YqH h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
enough(Index:YLs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YiV2 cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz Index)as(Res&Post).
exact(conj Res(conj Post(Wr f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz Index))). }
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Yle h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(Yqc s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
change(reached(Ydz(Yh f0))h site x)in At.
rewrite<-Lf in At,Root,Cbk.
refine(YTT input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End QcaY.
Module QcaZ.
Import QcaW Q3r Q3q QcaA QcaX Qca8 QcaY Qx1 Qdw Qd2 QbS QaC Q0J Qb0 Qay QcaS QcZn QcaV Q1F Qbm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qbd7 QTq QbS8 QcLr Q3j QLX QbZ Qao QcMB QbS7 QcVo QcRj QcRn QCE QcaR Qwd QdU QNU Qat Qb1 QZ QT Qan QaF QfE QbI QaE QaU Qqe QOQ Qqf QQ QbO QbF Qac QWy QRG Q0Q Qai Qaq QJ Qab Q1S Q1m Q23 QZm QAC QfL QY QaL QN QG QhX Qas Q0J Qb0 Qay QcaS QcZn QcaV Q1F Qbm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qbd7 QTq Qat QbS8 Qb1 QZ QT QcLr Q3j QLX QbZ Qan QaF Qao QfE QbI QaE QcMB QaU Qqe QOQ Qqf QQ QbO QbF QbS7 Qac Qai Qaq QJ Qab Q1m QcVo QAC QcRj QcRn QfL QY QaL QN QG QCE QhX Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YigE input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in YgM start Yz s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 h ->Y7 s -> (forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev -> (forall site f args x p ls rt rv z, (f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") -> (f=strlit "get_account" ->sender_site site=true) ->reached(YeD op)h site x ->YN site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->G z) ->forall pre result,evaluate(YeD op,h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
pose proof Origin as(out&O&Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(After:w2n log+YP<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(YigB cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Reg Enter Eval Good Lz Index.
destruct(classic(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost"))as[Kind|Other].
- destruct(YiV1 cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap BL After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz(Index Kind))as(R&Q&_).
refine(conj R(conj Q _)).
refine(Yife cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _ f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz(Index Kind)).
refine(Yifh bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia)ltac:(lia)Incl _).
exact(YigC bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room).
- assert(Cases:f=strlit "get_account" \/op=241/\f=strlit "is_account_alive")by(clear -Names Other;tauto).
pose proof(Wr site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz)as Next.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+destruct(YiVf cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here x p ls rt rv z At Enter Eval Good Old)as(R&Q&_);exact(conj R(conj Q Next)).
+pose proof(YSY input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YiVe cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here x p ls rt rv z At Enter Eval Good Old)as(R&Q&_);exact(conj R(conj Q Next)).
Qed.
End TrackCache.
End QcaZ.
Module Qcaa.
Import Qan QSf QcaC Q4w Qay QgW Qca5 QcZk Qdw QcF Qx1 QbS QaC Qd2 Qca6 Qca8 QcZn QcXA Qk9 Qkf QOQ QaF QfE Qae QfL Qar Qag Qew QbW Qau.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW Qwd QdU Qb3 QNU Qat Qzr Qb1 QT Qoo QbZ QaF Qao QaG QfE QbI QaE Qgy QaU Qqe QsJ QQ Qac QWy Q1E QVb Qai Qaq QJ Qab QmG Q3k QfL QY QaL QN QG Qak QhX Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YigF input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeD op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in G x ->G z.
Proof.
intros D start builder Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl(out&Init&Path)Nib Sp Pl Bounds KeyGap Room Cover Sub G(Reg&Covered).
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Regions).
destruct(YsY a u e x z Yb4 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YE e ev)by(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5N op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr Ev At Yes Here En Ix(YLY op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a x addr Regions Key)))as(key&Key&Arg).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YiT x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Visit.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Ken:Ycv bs tx msg fence first en key).
{ destruct Key as[K|K];[now left|right].
exact(Ycf x en bs tx msg fence first key(Ya3 x en _ _ _ _ _ eq_refl)K). }
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x en eq_refl Reg)as Re.
split.
+refine(Yifj bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)en z rv key _ Run Lz Arg Ken Re).
exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Rp)).
+pose proof(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Lz(proj1 Lay)key(Yw7 bs tx msg fence first en key Ken(proj2(proj2 Ien)))Arg Ien owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)sel en z Mx(Yow _ _ _ _ x en eq_refl Covered)_ Dom Byte _ _ _).
*intros h H.
pose proof(proj1(proj1 Re))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YfXt en z(w2n hp)rv(proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
*refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_get_account,en)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*refine(Yap(Yaf false)YhK _(Yh guestFn_get_account,en)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*intros b len O L _ addr Cell;apply Frozen;split;[unfold YA in Cell;lia|exists b,len;exact(conj(Sub b len O)Cell)].
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yin(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Qcaa.
Module Qcab.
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
Import QaC Qb3 QZM QT QU Qan Qah QSt QQ QbO Qt5 Qod QY6 Qac Qai QJ QjQ QnN QY QQ6 QaL QaQ QQX QN QG QyJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem history_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,((account_key_phase true s tx key/\Yfm s bs key) \/ (Yfr s tx 8 20 key/\Yfr s bs 72 20 key)) ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall X,YZ s bs tx msg fence first X ->YZ t bs tx msg fence first X/\frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YHt(Yh guestFn_get_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YZ u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y4o en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf3f en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(Result:Yam t bs pl rows n bo arr tx log builder msg fence first/\ YZ t bs tx msg fence first O/\frozen O bs s t).
{ destruct Kind as[(Kp&Kb)|(Kp&Kb)].
- exact(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88). }
destruct Result as(_&Own&Keep).
split;[exact(YdZ t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros a(Lo&b&len&R&C).
apply Keep;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Qcab.
Module Qcac.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbf Qjr QbYT QbUS Qih Qat QT QU Qan QaF Qaa Qah QaE Qgy QQ QbO QbF Qac Qai Qaq QJ Qb0 QmG QRX QY QN SiteTracker QG Qad.
Import Q3Y Qcab QfL Qud QyJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem history_alive_bundle input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\frozen X bs en z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiT en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygl x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
assert(Mid:C y/\frozen X bs en y).
{ pose proof(YAh en x bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Live)as Initial.
destruct Initial as(Rt&item&address&inner& (Place&Cache) &Gaps&Loc0&High&Rows&Sep).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)X Rt)as(Next&Keep).
split;[split;[exact Next|]|exact Keep].
exists item,address,inner;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Sep))))).
- exact(YiQu input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys At U P B ltac:(lia)Layout Sponge target(or_introl(conj Kp Kb))eq_refl Cache Place).
- exact(YgHX input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ intros q Tq;exact(eq_trans(f_equal(fun g=>fst g q)Data)(proj2 Mid q Tq)). }
eapply(YAh y _ bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact(proj1 Mid)].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem history_destruction_alive input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z/\frozen X bs x z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(YU2 h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaM _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(history_alive_bundle input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w ws X D Sys(reached_trans _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(YiT x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (YAh x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Old)Run).
Qed.
End Qcac.
Module Qcad.
Import Qaj Qcu Qcac QbUV Qcp QlO Qao Qab Qar QcZz QcXA Qk9 QcZk Qdw QcF QaC QbS Qcr Qew Qag QbW Qae Qx1 Qd2 Qay.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbf Qjr QbYT Qih Qat QT QU Qan QaF Qaa Qah QaE Qgy QQ QbO QbF Qac Qai Qaq QJ Qb0 QmG QY QN SiteTracker QG Qad.
Import Q3Y QfL Qud.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YigG input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let R:=Yfv dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in YgM start main sys ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->YH ev ->Ya6 en ev rec ->G en ->R en ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\G z/\R z/\Ya6 z ev rec.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode G R(out&Init&Origin)Nib Sp Pl Bounds Gap Room Sub Fr Stack Reg Rx Live Run.
destruct(history_alive_bundle input ctxt s0 k sys en z o ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X D Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run)as(Post&Keep).
split;[exact Post|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiT en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygl x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
pose proof Bounds as(_&JB&BA&AT&AF).
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns en x eq_refl Reg)as Gx.
assert(Gy:G y).
{ exact(YifP input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y _ target D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Origin At))) (reached_trans _ _ _ _ _ _ Sys At)B ltac:(lia)Room Sub Gap eq_refl(or_introl(or_intror Mode)) (proj1 Gx)(proj2 Gx)). }
pose proof(YgHb input ctxt s0 k x y target _ lower bs pl rows n bo arr tx log builder msg fence first ev rec D M0(reached_trans _ _ _ _ _ _ Sys At) (proj1 I)Kp eq_refl Fr(YiC en x ev rec eq_refl Stack)U P B ltac:(lia))as Sy.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Exit.
assert(Same:Yl z=Yl last)by(subst z;reflexivity).
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
assert(Dg:globals last=globals y)by exact(f_equal snd Data).
pose proof(proj1(proj1 Gy))as(top&_&_&_&H&_).
split.
- apply(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last z Same).
refine(Yi0K bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns y last top My(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Dom Byte H _ _ Gy).
+intros;now rewrite Dg.
+intros q _;exact(f_equal(fun g=>fst g q)Data).
- split;[|exact(YiC y z ev rec(eq_trans(f_equal(@Yx _)Same)Data)Sy)].
apply(Yow _ _ _ _ last z Same).
destruct(evaluate_invariants _ _ _ _ B)as(Dm&_&Bt&_).
refine(YN2 dir tx(w2n arr+128)X en last M Rx _(eq_trans Dom Dm) (eq_trans Byte Bt)_ _ _).
+intros h H0.
pose proof(proj1(proj1 Gx))as(hp&os&fs&wm&Ptr&_&Max&_).
change(Yn x h)in H0;unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(YhV(Yh guestFn_get_account_optional)x y(w2n hp)_(proj1 M)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))B)as(q&Q&Span).
exists q;split;[unfold Yn;now rewrite Dg|exact(proj1 Span)].
+rewrite Dg;refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+rewrite Dg;refine(Yap(Yaf false)YhK _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+intros base len Own High _ watch Cell;rewrite<-(f_equal(fun st=>memory st watch)Same:memory z watch=memory last watch);apply Keep;split;[unfold YA in Cell;lia|exists base,len;auto].
Qed.
Theorem YigH input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjh q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->let G:=fun u=>YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let R:=Yfv dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in YgM start main sys ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->C x ->G x ->R x ->Ya6 x ev rec ->C z/\G z/\R z/\Ya6 z ev rec.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run G R Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(YU2 h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaM _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(YigG input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w ws X cell dir floor packet stop owns ev rec D Sys(reached_trans _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(YiT x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit)Out Nib Sp Pl Bounds Gap Room Sub Fr(YiC x y ev rec eq_refl Stack) (Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg) (Yow _ _ _ _ x y eq_refl Covered) (YAh x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Old)Run).
Qed.
End Qcad.
Module Qcae.
Import Qcad QeY Qcp Qqf Qan QcaC Qay Qca5 QcZk Qdw QcF Qx1 QbS QaC Qd2 Qca6 Qca8 QcZn Qk9 Qkf QOQ QaF QfE QfL Qau.
Import asm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QX4 Qwd Qat Qzr Qb1 QT Qp0 QkW Qoo QLX QbZ QaF Qaa Qao QAE QfE QaE QaU Qtj Qqe QsJ QQ QbO Qac Q1D Qai Qaf Qaq QJ Qb0 Qab Qaj Q3Z Q3Y QmM QfL QY QN QG Qak QLi QhX Qas Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YigI input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeD 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->rjbL x ev rec x -> (forall b len,sel b len ->X b len) ->YgM start Yz a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in G x ->G fin.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed Bx Incl Origin Nib Sp Pl Bounds KeyGap Room Cover G(Reg&Covered).
destruct(YsY a u e x fin Yb4 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi6s input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXH D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi6t _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYb 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as Pin.
assert(Small:Yjh inner bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct(proj1(Y8U bs pl rows n bo arr tx log buf msg fence first ws kb X cacheTag inner Pin))as(Rt&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
split;[exact(Yet inner bs tx msg fence first sel X Rt Incl)|].
exists item,address,items;refine(conj Place(conj Gap0(conj Loc(conj _(conj Rows _))))).
- intros b len H;exact(High b len(Incl b len H)).
- intros q I b n0 c sz O;apply(Sep q I b n0 c sz).
destruct O as[O|O];[left;exact(Incl b n0 O)|now right]. }
pose proof(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x inner eq_refl Reg)as Re.
destruct(YigG input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf msg fence first _ ws sel cell dir floor packet stop owns ev rec D Site Rp U Saved Lz Floor Before After Work Ien Arg Range Origin Nib Sp Pl Bounds ltac:(lia)Room Cover Fe(YiC x inner ev rec eq_refl(proj1(proj1(proj1 Bx))))Re(Yow _ _ _ _ x inner eq_refl Covered)Small Run)as(_&Post&Read&_).
exact(conj Post Read).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Qcae.
Module Qcaf.
Import QcaZ Qcaa Qcae QcaW Q3r Q3q QcaA QcaX Qca8 QcaY Qx1 Qdw Qd2 QbS QaC Q0J Qb0 Qay QcaS QcZn QcaV Q1F Qbm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qbd7 QTq QbS8 QcLr Q3j QLX QbZ Qao QcMB QbS7 QcVo QcRj QcRn QCE QcaR Qwd QdU Qat Qb1 QZ QT Qan QaF QfE QbI QaE QaU Qqe QOQ Qqf QQ QbO QbF Qac QWy QRG Q0Q Qai QJ Qab Q1S Q1m Q23 QZm QAC QfL QY QaL QN QG QhX Qas Q0J Qb0 Qay QcaS QcZn QcaV Q1F Qbm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qbd7 QTq Qat QbS8 Qb1 QZ QT QcLr Q3j QLX QbZ Qan QaF Qao QfE QbI QaE QcMB QaU Qqe QOQ Qqf QQ QbO QbF QbS7 Qac Qai QJ Qab Q1m QcVo QAC QcRj QcRn QfL QY QaL QN QG QCE QhX Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YigJ input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in YgM start Yz s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 h ->Y7 s -> (forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev -> (forall b len,sel b len ->X b len) ->forall pre result,evaluate(YeD op,h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ InX.
pose proof Origin as(out&O&Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(After:w2n log+YP<=w2n tx)by lia.
refine(YigE cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+exact(YigF input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet stop owns sel D BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here x p ls rt rv z At Enter Eval Good Origin Nib Sp Pl Bounds KeyGap Room Cover Incl Reg).
+pose proof(YSY input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
exact(YigI cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet stop owns sel D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here x p ls rt rv z At Enter Eval Good Old Bx InX Origin Nib Sp Pl Bounds KeyGap Room Cover Reg).
Qed.
End TrackCache.
End Qcaf.
Module Qcag.
Import Qac QcZn QbyG Qbmx Qcp Qtk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QbeU QbeW QQ7 Qbbt Q5O QbYe QbYk Qzr QT Qfb QbZ QaF Qao Qbp QaG Q6L QaU Qbm Qqf QaN QQ QbO Qai Qb9 QJ Qab Qaj QmM QfL QY QN QG Qld Qas Qa6.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma YigK input ctxt s0 k lower(s h t:S)f0 r ev rec ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t -> (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Reg x in(forall pre result,evaluate(before_mark Yb4(Yh f0),h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre) -> (forall pre u en mid val,evaluate(before_mark Yb4(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb4 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybm en ->YE en ev ->Yx en=Yx u ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YFr u en ->rjbL h ev rec pre ->Layout pre ->Reg mid/\Ycp mid) ->Reg t/\Ycp t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->YsJ pre t ev ->Reg t/\Ycp t).
{ intros pre Mp((Ex&_) &_) (L&Snap)Tail.
destruct(YkJ pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:Ylk pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykb ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydy in Eq;cbn[Ykb List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
destruct(YhHo pre t Path)as(Dom&Byte&Keys).
split;[|exists ev,rec;auto].
exact(Yif4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t Mp Dom Byte Keys(Ygwc pre t Path)Snap). }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygdr h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&L).
destruct(Reject t(YI _ _ _ _ Early Mh)LiveP L(Y0c t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&L).
destruct(classic(YsJ pre t ev))as[Tail|No].
{ destruct(Reject pre(YI _ _ _ _ Run Mh)LiveP L Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(Ywj input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
destruct(evaluate(Ybm,en))as[res z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ Here Exec E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yge6 f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
destruct(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP L)as(Post&child&cr&F&Floor&Fit&Stack).
split.
- refine(Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t(YI _ _ _ _ Call(path_mapped _ _ _ _ Mh Reach))_ Post).
exact(conj(f_equal(@globals 64 _)Back)(conj(f_equal(@memaddrs 64 _)Back)(conj(f_equal(@be 64 _)Back) (fun a _=>f_equal(fun x=>memory x a)Back)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(YiC mid t child cr(f_equal(@Yx _)Back)Stack)))).
Qed.
End Loss.
End TrackCache.
End Qcag.
Module Qcah.
Import Qcu Qdm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QdU Qb1 QT QbZ QaF Qao QfE QbI Qah Qqe QQ Qac QVb QcP2 Qai QJ Qab Qbfy QY QaL QN QG QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YigL input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->Yaw pre ->Ybw pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YghG h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YiEA input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)as((Cells&Reg) & (R&_&Reads) &Journal).
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Time bs tx Bs Ts)as(Order&Linked&_).
assert(Tables:Ybw pre bs pl rows n bo arr tx log builder msg fence first)by exact(conj R(conj Reads(conj Order Linked))).
destruct(YLY 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Cells)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End Qcah.
Module Qcai.
Import QcaA QcaX Qca8 QcaY Qx1 Qdw Qd2 QbS QaC Q0J Qb0 Qay QcaS QcZn QcaV Q1F Qbm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qbd7 QTq Qat QbS8 Qb1 QZ QT QcLr Q3j QLX QbZ Qan QaF Qao QfE QbI QaE QcMB QaU Qqe QOQ Qqf QQ QbO QbF QbS7 Qai QJ Qab Q1m QcVo QAC QcRj QcRn QfL QlC QY QaL QN QG QCE QhX Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YigM input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in YgM start Yz s ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad h ev ->Y7 h ->Y7 s -> (forall b len,sel b len ->owns b len) ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in Yam s bs pl rows n bo arr tx log builder msg fence first ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->forall pre result,evaluate(Ydz(Yh f0),h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yj pre ev 88=Yj h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out&O&Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(After:w2n log+YP<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(YigD cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 _).
refine(Yife cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _).
refine(Yifh bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia)ltac:(lia)Incl _).
exact(YigC bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room).
Qed.
End TrackCache.
End Qcai.
Module Qcaj.
Import Qbv QY.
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
Import QbdZ Q4j QbdV Qbdk QZ QT Qa2 QbZ Qcq Qc1 Qaa QbL Qao QaG Q2m QuB QQ Qjq QgE QpT Qac Qjz QJ Qab Qaj Qjm Qk6 QN Qld QTU Qas QbF Qa3 Qbdm QaP QbWi Qbs Qxp Qjt Qjd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbdn QRV QbFt Qcp QbK Qb9 QG.
Lemma YigN input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybm s ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->message_site s t ev rec ->Ycp t.
Proof.
intros D Root Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_) (site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len).
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(Ygc6 Ybm s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YKR;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHr en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq0 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7x en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YHW en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVx en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygc7 Ybm s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5h en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVa en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom(Ybs en msg 40)(Ybs en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YWT en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YE entry child)by(unfold YE;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(At:reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)entry)by exact(reached_trans _ _ _ _ _ _ Root LocalStart).
assert(Ready:Ya6 entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D At(or_introl eq_refl)).
- apply(Yf95 opened entry child Placed).
+intros a(i&I& ->);apply Above.
destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+destruct Placed as(base&height&cap&f&top&_&_&_&_&_&_&_&T&Fp0&Bot&Fits&Max).
rewrite Gentry;exists f,top;auto. }
assert(Q:YiO entry(Y8(memory entry)child 112)).
{ pose proof(Ybs entry child 112)as L;rewrite Ptr in L;injection L as E;rewrite<-E.
exact(YdD2 site entry msg(w2n msg)Room(N.le_refl _)(YA3 site entry Msite Men)HighCell Qt). }
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(YiC final t child cr Final(YfZZ input ctxt s0 k entry final child cr out D At Men Ready Fr Gap Q Body)).
Qed.
End Qcaj.
Module Qcak.
Import Qcaj QcaJ QcZn Qb9 QaC Qat QFh Qag Qew QbW Qaq QgF Qci Qaw Qtk.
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
Import Qbdn QbdZ Q4j Qbmw Qbeg Qbn6 QT QbZ Qan Qao Qbj QbR QfE Qah Qqf QQ QbF Qbd Qac Qqr QJ Qaj QfL Qpv QlC QY QN QG Qld Qae Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YigO input ctxt s0 k op(h pre en mid:S)ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh(Yax op))h -> (op=244 \/op=250) ->evaluate(Ydz(Yh(Yax op)),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh(Yax op))h Ybm en ->Ymy en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->YH ev ->w2n rec+104<=w2n ev ->Ypu en ev rec ->YaI en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->w2n YG<=w2n ws ->w2n bs<=w2n arr+128 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Ydh cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->let Reg:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in Reg pre ->Reg mid/\Ycp mid.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch((Stack&_) &_&Arena)Fr Sep Log Cs N Front Low Sub LayoutPre Reg Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:Y7 en).
{ unfold Y7,YaH;rewrite<-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(Yey pre en ev rec(eq_sym Data)Stack)as St.
pose proof(YgbY en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
pose proof(YgcD en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygwb en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_&q&address&items& (_&Cache) &_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as At.
split.
2:{ exact(YigN input ctxt s0 k en mid ev rec D At Men Aen Fr Sep St Push). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
assert(Range:YgD en).
{ destruct Aen as(p&fp&sp& (H&_) &B&L&_&_&_&A&_).
exists p;exact(conj H(conj B(conj L A))). }
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base) (Ybm,en)At eq_refl _ _ Launch Logic.I(N.le_0_l _)Range)as(stop&Hz&_&Lim&Al).
pose proof(Ygeb en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygwu input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
destruct LayoutPre as(_&item&ad&inner& (Placed&Cache0) &_).
destruct(Ylq pre ws bs item(proj1 Cache0)Placed)as(_&Bound).
refine(Yifs pre mid bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes top stop sel(YI _ _ _ _ Prefix(path_mapped _ _ _ _ M GlobalHit))Sub Low Htop Init Hz Al(conj Growth Lim)_ Dom Byte _).
- intros name[<-|[<-|[<-|[<-|[]]]]];rewrite(f_equal snd Data:globals pre=globals en).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+refine(Yap(strlit "bal_accounts")YhK _(Ybm,en)(proj1 Men)_ _ _ Launch);vm_compute;reflexivity.
+refine(Yap(Yaf false)YhK _(Ybm,en)(proj1 Men)_ _ _ Launch);vm_compute;reflexivity.
- intros a Above Below;apply Mem;lia.
Qed.
End TrackCache.
End Qcak.
Module Qcal.
Import QcZn QbyG Qbmx QZ Qcp Qtk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QQ7 Qbbt QbYe QbYd QbYk QT Qfb QbZ QaF Qao QaG QGa Q6L QbK QaU QbDy Qbm Qqf QaN QQ QbO QjG Qac Qai Qb9 Qqr QJ Qab Qaj QmM QfL QlC QY QN QG Qld Qa6.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma YigP input ctxt s0 k lower(s h t:S)f0 r ev rec ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Reg x in(forall pre result,evaluate(Ydz(Yh f0),h)=(result,pre) ->YaZ result ->rjbL h ev rec pre/\Layout pre/\Yj pre ev 88=Yj h ev 88) -> (forall pre en mid,evaluate(Ydz(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybm en ->Ymy en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->Layout pre ->Yj pre ev 88=Yj h ev 88 -> (exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Reg mid/\Ycp mid) ->Reg t/\Ycp t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->YsJ pre t ev ->Reg t/\Ycp t).
{ intros pre Mp((Ex&_) &_) (L&Snap)Tail.
destruct(YkJ pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:Ylk pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykb ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydy in Eq;cbn[Ykb List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
destruct(YhHo pre t Path)as(Dom&Byte&Keys).
split;[|exists ev,rec;auto].
exact(Yif4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t Mp Dom Byte Keys(Ygwc pre t Path)Snap). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Ylj(Yh f0))=fst(Ylj(Ypn op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgO[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj(Yh f0)))QGa.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- destruct(YfQX op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP& (Pin&Rpre) &Log).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP(conj Pin Rpre)Log(ex_intro _ _ eq_refl) (One eq_refl))as(Post&child&cr&F&Floor&Fit&Stack).
pose proof(One eq_refl)as Final.
split.
- refine(Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t(YI _ _ _ _ E(path_mapped _ _ _ _ Mh R))_ Post).
exact(conj(f_equal(@globals 64 _)Final)(conj(f_equal(@memaddrs 64 _)Final)(conj(f_equal(@be 64 _)Final) (fun a _=>f_equal(fun x=>memory x a)Final)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(YiC mid t child cr(f_equal(@Yx _)Final)Stack)))). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(YgQN en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(Reject pre(YI _ _ _ _ Run Mh)LiveP(conj Pin Rpre) (YgQT h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YfQY op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP& (Pin&Rpre) &Log);exact(Reject t(YI _ _ _ _ Early Mh)LiveP(conj Pin Rpre)(Y0c t ev)). }
destruct(Prefix pre None Run I)as(LiveP& (Pin&Rpre) &Log).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywj input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre(YI _ _ _ _ Run Mh)LiveP(conj Pin Rpre) (YgQZ h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End TrackCache.
End Qcal.
Module Qcam.
Import QcZY Qcp QcaH Qdm Qkt QdU QcLT Qan Qae QaC QbS QcaG QcZn QcZk Qdw Qx1 Qd2 Qtk.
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
Import QcLc QcOY QcRE QcRF Q6w QcVz QcOZ QxL QJO QMD QJP QeB QZ Qhg Qag QE8 QcK QbL Qao QAI QKJ QBc QNv QNy QBa QkG QIb QcaI QcaM QcaP QcZX QFh QbdZ Qbg6 Qb3 QA3 QxH QDI QFp QbgF Qbg9 Qjd Qan Qaa QbK Qaj QmM QNw QcW6 QNx QNm Qud Qpv Qcaf Qcag Qcah QgW QHo QGQ QdU Qat QT QaF Qbj QaG Qqe QQ QbO QbF Qac Qai Qb9 QJ Qab QJp QAC QIp QfL QY QN Qdm QG Qae Qba Qas Q4j Qcai Qcak Qcal QcaA QcaX Qca8 QcaY Qx1 Qdw Qd2 QbS QaC Qah Q0J QcaS QcZn QcaV Q1F.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd5 Qbd7 Qb3 QTq Qat QbS8 QZ QT QcLr Q3j QLX Qan QaF Qaa Qao QcMB Qqe QOQ QQ QbO QbF QbS7 Qac Qai Qb9 QJ Qab Qaj Q1m QcVo QAC QcRj QcRn QfL QY QN QG Qae QCE Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Import QrL Qjq Qbg8.
Local Example YdDG:forallb(fun key=>forallb(Qag.entry_ok key Yd1c)(functions guestAst) &&Qag.keeps_key key Yd1c(Yh guestFn_frame_open))(strlit "ws"::Yi7)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YigQ sel ws kb input ctxt s0 k lower(a u z last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop)m v ca sender(sp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let base:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YgM start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbV bs tx log bo arr floor ->w2n YG<=w2n ws ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel -> (forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->YH ev ->w2n rec+104<=w2n ev ->let Q:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in reached Yz a Yfw z ->YYQ z ev rec m(n2w 2) ->YiX z(strlit "csnap"::YfT) ->Y7 z ->qbb e ev rec z ->Ybw z bs pl rows n bo arr tx log builder msg fence first ->Yj z m 32=panSem.Word ca ->Yci z bs tx msg fence first ca ->Yj z m 16=panSem.Word sender ->Ycv bs tx msg fence first z sender ->w2n m+176<=w2n sp ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->Q z ->evaluate(Yfw,z)=(Some(panSem.Return v),last) ->Q last/\Ycp last.
Proof.
intros D boot builder base U P Nib Sp Pl(o&Out&Origin)DRun Time J0 Bounds Front Seed Incl RoomP Cover Fr Sep Q Reach(_&Ez&Cz&Cm&Kind)Sc Arena Bank Tbl Target K From Sender Room Ptr Held Eval.
pose proof(reached_trans _ _ _ _ _ _ Out Origin)as Site.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(Yfo z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiKi Yz a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YoA z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact From|rewrite Yo by lia;lia]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(Yfa z op entry _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At DRun Call)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(De:memaddrs entry=memaddrs z)by(rewrite(YbJ _ _ _ _ At);symmetry;exact(YbJ _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).
assert(Keys:forall key,List.In key(strlit "ws"::Yi7) ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)YdDG key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;split;reflexivity).
pose proof(path_mapped _ _ _ _ M Entry)as Mi.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D Entry(or_introl eq_refl))as Em.
assert(Mode:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
split.
2:{ assert(St:Ya6 entry child cr).
{ refine(Yiet op opened entry ev rec m child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)_ _ _ Bound Msg Tag Open G Act C Other Fc Em).
- unfold YE;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge. }
exists child,cr;refine(conj Fc(conj Bottom(conj Gap _))).
exact(YiC final last child cr End(Yier input ctxt s0 k lower entry final child cr out m D M Entry Mi St Fc Gap Bottom Link Mode U P TimeE Call)). }
assert(Started:Q final).
2:{ refine(Yif5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned RoomP final last(YI _ _ _ _ Call Mi)_ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dl(eq_sym(eq_trans Df De)))(conj(eq_trans Bl(eq_sym(eq_trans Bf Be0))) (fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(Yifr bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen Owned RoomP entry final child cr out Mi Em Act C Fc Bottom Gap _ Call).
intros p y r Pro Eq Body Flow.
pose proof(N.le_trans _ _ _ TimeE(Ya7 _ _ _ _ _ _ _ _ Pro Call Body))as TimeP.
pose proof(reached_trans _ _ _ _ _ _ Entry Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
assert(Initial:Q p).
{ refine(Yif4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned RoomP z p Mz(eq_trans(f_equal(@memaddrs 64 _)Eq)De) (eq_trans(f_equal(@be 64 _)Eq)Be0)_ _ Held).
- intros key I;rewrite(f_equal globals Eq:globals p=globals entry);exact(Keys key(or_intror I)).
- intros q L;rewrite(f_equal memory Eq:memory p=memory entry);apply Lower;lia. }
destruct Seed as(_&item&ad&inner& (Placed&Cache) &_).
destruct(Ylq a ws bs item(proj1 Cache)Placed)as(_&Limit).
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals Eq:globals p=globals entry),Keys by now left.
rewrite(dispatch_journal input ctxt s0 k a _ z(strlit "ws")D Site Reach ltac:(split;vm_compute;reflexivity));exact World. }
assert(Ap:YE p child)by(change(YE(Yl p)child);now rewrite Eq).
pose proof Bounds as(BL&LB&BA&AT&AF).
refine(Yig0 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen(fun b len H=>Cover b len(or_introl H))ltac:(lia)Owned RoomP input ctxt s0 k p y child(cr+n2w 103)%w lower r ws D Visit Ap Fc ltac:(lia)_ _ Front ltac:(lia)W Initial Body Flow TimeP _).
- change(Yhu(Yl p)child(cr+n2w 103)%w);rewrite Eq;exact Fresh.
- intros w High;exact(Y11 input ctxt s0 k lower entry p cr child m D U P Entry ltac:(now rewrite Call)Act Fc Link Bottom Mode Pro Eq w ltac:(lia)).
- assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals Eq).
exact(Yig5 buf cell dir floor packet stop owns chosen input ctxt s0 k lower p r y child m bs pl rows n bo arr tx log msg fence first sender ca D U P Visit(ex_intro _ o(conj Out(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ At Pro))))Nib Sp Pl Bounds RoomP Cover Incl Initial Body TimeP Ap Fc(eq_trans(Cells _ _)Link) (Yeg entry p _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Te)ltac:(now rewrite H) (eq_trans(Cells _ _)Sent) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ Eq)SenderEntry) (YgU entry p _ _ _ _ _ ca(Ya3 entry p _ _ _ _ _ Eq) (or_intror Ke))).
Qed.
End TrackCache.
End Qcam.
Module Qcan.
Import Qaj Qb9 Qcp Qcam QcaH Qdm Qkt QdU QcLT Qan QaC QbS QcaG QcZn Qk9 QcZk Qdw Qx1 Qd2 Qtk.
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
Import QgW QxL Qbfh QeB Qat QZ Qhg QU QE8 QcLc Qyq QaF Qaa Qao Qah Qtp Qtj QQ QcOY Qac Qai QAI QJ Qab QKJ QcRE QcRF QBc Q6w QcVz QcOZ QmM QBa QfL Qud QY QN QkG QG QIb Qay Qas.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YigR sel ws kb input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let base:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->YgM start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->YH ev ->w2n rec+104<=w2n ev ->Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Ywk w msg ->evaluate(Yio,w)=(None,mid) ->let Q:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in Q w ->exists child z last rv ca sender(sp:word 64),reached Yz a Yfw z/\ YYQ z ev rec child(n2w 2) /\YiX z(strlit "csnap"::YfT) /\ Y7 z/\qbb e ev rec z/\Ybw z bs pl rows n bo arr tx log builder msg fence first/\ Yj z child 32=panSem.Word ca/\Yci z bs tx msg fence first ca/\ Yj z child 16=panSem.Word sender/\Ycv bs tx msg fence first z sender/\ w2n child+176<=w2n sp/\FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord child) /\ Q z/\evaluate(Yfw,z)=(Some(panSem.Return rv),last) /\Yl mid=Yl last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run Q(Reg&Covered).
destruct Under as(out&Init&Route).
pose proof(reached_trans _ _ _ _ _ _ Init Route)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDA w mid ev rec(proj1 Mw)(proj2(YiAM w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)as(child&s&z&caller&last&rv&Same&Seed&Kind&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
subst caller.
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YiDB w s msg Frame Seed Launch)as Start.
destruct(YWS s bs pl rows n bo arr tx log builder msg fence first Start(YfE w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yi4F s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yi4G input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(YhE e w s ev rec Frame Bank)Pre))as Iz.
destruct(YiAN bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yfo s ev rec(proj1(proj1(YhE e w s ev rec Frame Bank))))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
assert(Qs:Q s)by exact(conj(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg) (Yow _ _ _ _ w s Frame Covered)).
pose proof(Yifo bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z D U P Nib Sponge Bl Arr(ex_intro _ out(conj Init Route))Path Body Cut Ms T J Geo GapKey Sub RoomP Cover Cm Cell K Kind Sp Pre Qs)as Qz.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yo by lia;reflexivity).
unfold Yj;apply Above;lia. }
assert(Child:child=m).
{ destruct Bind as(_&_&_&L&_).
unfold Ya in Cm,L;rewrite Names in L by auto;rewrite Cm in L;now injection L. }
subst child.
exists m,z,last,rv,ca,sender,sp.
refine(conj Visit(conj Bind(conj Keys(conj(YZj input ctxt s0 k lower _ a z D U P Root Visit Time) (conj Iz(conj Tz(conj _(conj Kz(conj _(conj _(conj Room(conj _(conj Qz(conj RunO Exit)))))))))))))).
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Ycf s z _ _ _ _ _ _ All Cr)].
- rewrite Close by(cbn;tauto);exact Sp.
Qed.
Lemma registered_stack_frame(x y:S):Yl y=Yl x ->Ycp x ->Ycp y.
Proof.
intros E(ev&rec&Fr&Lo&Hi&St).
exists ev,rec;exact(conj Fr(conj Lo(conj Hi(YiC x y ev rec(f_equal(@Yx _)E)St)))).
Qed.
Lemma YigS sel ws kb input ctxt s0 k lower(a u w mid e:S)v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let base:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n YG<=w2n ws ->Ydh cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YgM start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->YH ev ->w2n rec+104<=w2n ev ->Yr5 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->let Q:=YEV bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in Q w ->Ywk w msg ->evaluate(Yio,w)=(v,mid) -> (v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->Q mid/\(v=None ->Ycp mid).
Proof.
intros D start builder base U P Nib Sponge Bl Front Bundle Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap Seed Q Held Launch Run Cases.
assert(Arr:w2n pl<=w2n arr+128)by(destruct Geo as(BL&LB&BA&_);lia).
destruct Cases as[->|[err ->]].
- destruct(YigR sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap Seed Launch Run Held)as(child&z&last&rv&ca&sender&sp&Visit&Bind&Keys&Arena&Bank&Tables&To&Key&From&Read&Space&Ptr&Qz&Call&Exit).
destruct(YigQ cacheTag sel ws kb input ctxt s0 k lower a u z last e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen child rv ca sender sp D U P Nib Sponge Bl Under Body Cut Journal Geo Front Bundle Sub RoomP Cover Fr Gap Visit Bind Keys Arena Bank Tables To Key From Read Space Ptr Qz Call)as((R&C) &Stack).
split;[|intro;exact(registered_stack_frame last mid Exit Stack)].
exact(conj(Yui bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last mid Exit R) (Yow _ _ _ _ last mid Exit C)).
- split;[|discriminate].
exact(Yifp cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first err cell dir floor packet stop owns chosen D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Seed Launch Run Held).
Qed.
End TrackCache.
End Qcan.
Module Qcao.
Import Qcan.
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
Import QZ QdZ QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaQ Qb3 QRW.
Definition YigT(s:state 64 HostMemory.HostMemory)bs tx msg fence first:= (exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\Yj s msg 32=Word ptr) \/ (Yx9 s msg/\exists key extra,Yj s msg 32=Word key/\ YZ s bs tx msg fence first extra/\Yca 20 extra key).
Lemma YigU(s:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop):YZ s bs tx msg fence first owns ->YigT s bs tx msg fence first ->exists wider:word 64->N->Prop,YZ s bs tx msg fence first wider/\ (forall b len,owns b len ->wider b len) /\ ((exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\Yj s msg 32=Word ptr) \/ (exists key,Yj s msg 32=Word key/\aligned 3 key=true/\w2n msg+176<=w2n key/\Yca 20 wider key)).
Proof.
intros R[Low|(Place&key&extra&Name&T&Q)].
- exists owns;auto.
- exists(fun b len=>owns b len \/extra b len).
split;[exact(YiM s bs tx msg fence first owns extra R T)|split;[auto|]].
destruct(Place key Name)as(A&L).
right;exists key;refine(conj Name(conj A(conj L(conj(proj1 Q)_)))).
intros a At;destruct(proj2 Q a At)as(b&len&Claim&Cell).
exists b,len;exact(conj(or_intror Claim)Cell).
Qed.
End Qcao.
Module Qcap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhb Qaa Qb0 Qab QpU QN Qar Qau Qae Qcy.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcC QeF QaQ.
  Definition YigV(bs arr:word 64) (item:table_instance) :=forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n arr+128<=w2n b.
Lemma YigW(start s:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item owns:Ya5 start world ->Ych s world bs ->Yaz s world item ->YigV bs arr item ->YZ s bs tx msg fence first owns -> (forall b len,YV item b len ->w2n arr+128<=w2n b ->owns b len) ->YdQ start s bs arr.
Proof.
intros Work Placed(h&Ptr&_&_&_&Cache)Gap(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&Bl&_&_&Group&_)Own.
exists h,world,item;refine(conj Ptr(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Gap b len Seg)as[Low|Late];[now left|right;split;[exact Late|]].
intros top xs Bind Ready r I c k Sg.
assert(Old:forall q,List.In q old ->List.In q((old++fresh)++warm)).
{ intros q J;apply in_or_app;left;apply in_or_app;now left. }
assert(E:xs=old).
{ refine(YhR s top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(YaQ s top q(Ready q Iq)).
- intros q Iq;exact(proj1(proj1 Group q(Old q Iq))). }
subst xs;exact(proj2(proj1 Group r(Old r I))b len c k(Own b len Seg Late)Sg).
Qed.
Import Qoh Qa2 QU QnG ProtectedGlobal QavK QQ QZ.
Import pan_commonProps.
Lemma YigX key: (key=strlit "ws" \/key=strlit "heap_ptr") ->call_global_check key(preserves_key key 5)YkY=true.
Proof. intros[-> | ->];vm_compute;reflexivity. Qed.
  Theorem YigY(start s t:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item(owns:word 64->N->Prop)packet rv:mapped s ->Ya s(strlit "out")packet ->w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->Ya5 start world ->Ych s world bs ->Yaz s world item ->YigV bs arr item -> (forall b len,YV item b len ->w2n arr+128<=w2n b ->YU b len packet 96/\owns b len) ->YZ t bs tx msg fence first owns ->evaluate(YkY,s)=(Some(panSem.Return rv),t) ->YdQ start t bs arr.
Proof.
intros M Out Before End Work Place(hp&Ptr&A&Cap&Low&Cache)Gap Apart Tables Run.
assert(Keys:forall k,k=strlit "ws" \/k=strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbP k _(YbL k 5)YkY(YigX k K)s t _(proj1 M)Run). }
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ intros a Bound;refine(YeDH s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yo in*by lia;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
refine(YigW start t bs arr tx msg fence first world item owns Work _ _ Gap Tables(fun b len Seg Late=>proj2(Apart b len Seg Late))).
- exists lo,hi;split;[exact Min|].
apply(YrD s t world bs lo hi(Yq item)Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists hp;split;[unfold Yn;rewrite Keys by auto;exact Ptr|].
refine(conj A(conj Cap(conj Low(YiR s t hp hp world item Cache(N.le_refl _) (Keys _(or_introl eq_refl))Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold YA in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold YU in Sep;lia.
Qed.
End Qcap.
Module Qcaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhb Qaa Qb0 Qab QpU QN Qar Qau Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcC QeF QaQ.
Import Qa2 QU QnG ProtectedGlobal QavK QQ.
Import pan_commonProps.
Import Qcap QJI QavN.
Import list.
Theorem YigZ(start s t:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item(owns:word 64->N->Prop)packet bytes rv:mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->Ya5 start world ->Ych s world bs ->Yaz s world item ->YigV bs arr item -> (forall b len,YV item b len ->w2n arr+128<=w2n b ->YU b len packet 96/\owns b len) ->YZ s bs tx msg fence first owns ->evaluate(YkY,s)=(Some(panSem.Return rv),t) ->YdQ start t bs arr.
Proof.
intros M Out Room Owned End Work Place Live Gap Apart Tables Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&_&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k YrQ ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbP k _(YbL k 5)YkY(Check k K)s t _(proj1 M)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
pose proof(w2n_lt hp)as Limit.
refine(YigY start s t bs arr tx msg fence first world item owns packet rv M Out ltac:(lia)ltac:(lia)Work Place Live Gap Apart _ Run).
refine(YeD6 s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)Room Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;refine(YeDH s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yo in*by lia;lia.
Qed.
End Qcaq.
Module QsG.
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
Import Qti QcC Qoh QZ QT Qag QU Qcb Qan Quo Qma QqC QQ Qai Qaf Qc0 QJ Qvq QeF QN Qau QG Qd9 QjB Qae Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Lemma Yiga(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:YbR s bo arr pl rows n bs c ->w2n bs<=w2n arr ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YY7 s t hp bs ->YdQ start s bs arr ->YdQ start t bs arr.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep(h&world&item&Ptr&Work&Cache&Place&Gap).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(YlB s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(YiR s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[lia|lia|].
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia].
- exists lo,hi;split;[exact Min|].
apply(YrD s t world bs lo hi(Yq item)Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_&_& (h&log&buf&items&r&H0&_&_&_&_&_&_&_&_&Bounds&_) &_).
unfold Yn in H0;rewrite H in H0;injection H0 as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(YevX s t bs pl rows n bo arr c hp _ Cat H Dom Byte Keep Sep).
Qed.
Theorem Yigb(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:mapped s ->evaluate(Yrv,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->YdQ start s bs arr ->YdQ start t bs arr.
Proof.
intros M Run C Before Sep.
pose proof C as((Bs&_)&(idx&Journal)&_&hp&directory&parts&records&zones&keybuf&floor&Dir&_&_&_&_&_&Block&_).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_&_&Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
unfold Yn in H;rewrite H in Alloc;injection Alloc as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->globals last=globals s/\memory last a=memory s a)by(intros a Safe;exact(YXK en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
refine(Yiga start s(set_locals(locals s)last)bs pl rows n bo arr cell hp hp C Before H _(N.le_refl _)Dom Byte _ _ Sep).
- unfold Yn;cbn[set_locals globals];rewrite(proj1(Effects bs ltac:(lia)));exact H.
- cbn[set_locals globals];now rewrite(proj1(Effects bs ltac:(lia))).
- intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.
Theorem Yigc(start s t:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Qc0.fresh_tx_call s ->evaluate(Qc0.fresh_tx_call,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->YdQ start s bs arr ->YdQ start t bs arr.
Proof.
intros M B U P Time At Run C Before Cache.
destruct(Ytq start s t lower M B At U P Time Run)as(h&H&Tx&_&Dom&Byte&Older).
destruct(YPm start s t M B At Run)as(owner&stop&_&_&T&Ptr&_&Cap&_).
rewrite Tx in T;injection T as<-.
refine(Yiga start s t bs pl rows n bo arr cell h stop C Before H Ptr ltac:(lia)Dom Byte _ _ Cache).
- exact(Yap _ _(proj1 YiaP)(Qc0.fresh_tx_call,s) (YJ _ _(proj1 M)_ _ At)(proj2 YiaP)_ t Run).
- intros a L E _;exact(Older a L E).
Qed.
End QsG.
Module Q2s.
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
Import QcC Qoh QT Quo Qma QqC QJ QeF QN Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG QKT.
Import Qau Qa7 QaP QaN QJ Qab Qw9.
Import ProtectedGlobal QwK QiG.
Import extra.
Import Qagc.
Import Qdu.
Lemma Yigd(start s t:state 64 HostMemory.HostMemory)bs arr: (forall a,memory t a=memory s a) -> (forall k,List.In k[strlit "heap_ptr";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->YdQ start s bs arr ->YdQ start t bs arr.
Proof.
intros Mem Keys Dom Byte(hp&world&item&H&Work&Cache&Place&Gap).
exists hp,world,item;refine(conj _(conj Work(conj _(conj _ _)))).
- unfold Yn;rewrite Keys by(now left);exact H.
- eapply YiR;[exact Cache|lia|apply Keys;now right;left|exact Dom|exact Byte|intros;apply Mem].
- destruct Place as(lo&hi&L&Forest).
pose proof Cache as(_& (_&Slot) &_&Room&_).
exists lo,hi;split;[exact L|].
eapply YrD;[exact Forest|exact Slot|exact Room|intros;apply Mem].
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|];eapply Yevp;[exact Dom|exact Byte|exact Mem|exact R].
Qed.
End Q2s.
Module Qcar.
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
Import QT QaP QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import HostMemory.
Import Qagi Q2s QeF QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yige(start x y:S)bs arr:Yl y=Yl x ->YdQ start x bs arr ->YdQ start y bs arr.
Proof.
intros E;apply(Yigd start x y bs arr).
- intros a;exact(f_equal(fun s=>memory s a)E).
- intros k _;exact(f_equal(fun s=>FLOOKUP(globals s)k)E).
- exact(f_equal(@memaddrs 64 _)E).
- exact(f_equal(@be 64 _)E).
Qed.
Section Update.
Context(root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdQ start x bs arr).
  Definition Yigf(x:S):=exists hp,Yn x hp/\w2n hp<=w2n Yy/\ forall y top,Yn y top ->w2n hp<=w2n top ->memaddrs y=memaddrs x ->be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Live y.
End Update.
End Qcar.
Module QxR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhb Qb0 Qab QN Qar Qau.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcC QeF QaL QaQ.
Import QU QnG ProtectedGlobal QQ.
Import pan_commonProps.
Import Qcap.
Import list.
Import Qcaq Qcar Qbi QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition process_cache_exit(start s:S)bs arr tx msg fence first packet:=exists world item(owns:word 64->N->Prop)bytes,owns fence(w2n first-w2n fence) /\ (forall b len,YV item b len ->YU msg 176 b len) /\ owns packet bytes/\96<=bytes/\ Ya5 start world/\Ych s world bs/\ Yaz s world item/\YigV bs arr item/\ (forall b len,YV item b len ->w2n arr+128<=w2n b ->YU b len packet 96/\owns b len) /\ YZ s bs tx msg fence first owns.
Lemma process_exit_frame(start x y:S)bs arr tx msg fence first packet:Yl y=Yl x ->process_cache_exit start x bs arr tx msg fence first packet ->process_cache_exit start y bs arr tx msg fence first packet.
Proof.
intros Frame(world&item&owns&bytes&Region&MsgGap&Own&End&Work&Place&Live&Gap&Apart&Tables).
exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
refine(conj Own(conj End(conj Work(conj _(conj _(conj Gap(conj Apart _))))))).
- change(Ych(Yl y)world bs);rewrite Frame;exact Place.
- exact(YpV x y world item Live(f_equal(fun s=>(memory s,globals s))Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
assert(G:Ydc y h owns((os++fs)++ws)).
{ refine(Yls x y h h _ _ Group0(N.le_refl _) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)_).
intros;exact(f_equal(fun z=>memory z _)Frame). }
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:match goal with|- ?Z=>let app:=eval pattern y in Z in lazymatch app with ?P _=>change(P(Yl y));rewrite Frame;assumption end end.
Qed.
Theorem process_exit_to_wrapper(start mid post last ret:S)bs arr tx msg fence first packet:mapped post ->Yl post=Yl mid ->Ya post(strlit "out")packet ->evaluate(YkY,post)=(Some(panSem.Return(ValWord packet)),last) ->Yl ret=Yl last ->w2n msg+176<=w2n packet ->process_cache_exit start mid bs arr tx msg fence first packet ->YdQ start ret bs arr.
Proof.
intros M Frame Out Run Final Room Exit.
destruct(process_exit_frame start mid post bs arr tx msg fence first packet Frame Exit)as(world&item&owns&bytes&Region&MsgGap&Own&End&Work&Place&Live&Gap&Apart&Tables).
apply(Yige start last ret bs arr Final).
exact(YigZ start post last bs arr tx msg fence first world item owns packet bytes _ M Out Room Own End Work Place Live Gap Apart Tables Run).
Qed.
End QxR.
Module Qcas.
Import Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qiq Qey Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa7 QaQ QaT.
Import QcF QbOW QcXD QlE QcZn Qat QvH.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qau QSs QcC Qmq Qqi QxR Qoh Qhb QRa.
Import Parameters.
Section Interval.
Variables(s t:S) (bs tx msg fence first hp top:word 64).
Hypotheses(H:Yn s hp) (End:Yn t top) (Al:aligned 3 top) (Grow:w2n hp<=w2n top<=w2n Yy) (Dom:memaddrs t=memaddrs s) (Byte:be t=be s).
Lemma cache_in_interval world item:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yaz s world item ->Ych s world bs ->w2n bs<=w2n hp ->Yaz t world item/\Ych t world bs.
Proof.
intros W Keep(h&Ptr&A&Cap&Low&Ready) (lo&hi&Min&Forest)Bound.
pose proof(Yde s hp h H Ptr)as ->.
split.
- exists top;exact(conj End(conj Al(conj(proj2 Grow)(conj Low(YzS s t hp top world item Ready(proj1 Grow)Dom Byte W Keep))))).
- pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Ready as(_& (_&Slot) &Size&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(YrD s t world bs lo hi(Yq item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
Variables(pl rows n bo arr log buf:word 64).
Hypotheses(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")) (TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")) (Mem:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Lemma owning_interval(owns:word 64->N->Prop)world item:YZ s bs tx msg fence first(Ynh world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&Layout)(q&os&fs&ws&Target).
pose proof(Yde s hp h H(proj1 Layout))as ->.
pose proof(Yde s hp q H(proj1 Target))as ->.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&B&T&W&G&_).
pose proof Target as(_&_&_&_&_&_&_&_&_&_&B' &T' &W' &G' &_).
assert(E:old=os/\fresh=fs/\warm=ws).
{ split;[|split].
- refine(Ywf s hp hp bs _ _ _ B B' _ _);intros r I; [refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now left.
- refine(Ywf s hp hp tx _ _ _ T T' _ _);intros r I; [refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now right.
- refine(Ywf s hp hp msg _ _ _ W W' _ _);intros r I; [refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;now right. }
destruct E as(<- & <- & <-).
assert(Lay:YgV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ destruct Layout as(P&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(or_introl O)P0)]. }
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a(YJf s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C) (YtT s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
exact(YiYj s bs tx msg fence first hp old fresh warm owns Target t top End Al Grow BG TG Dom Byte Keep).
Qed.
End Interval.
Import Qfk.
Theorem packet_interval(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet(other:word 64->N->Prop)world:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) -> (forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YZ s bs tx msg fence first other ->YnO s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->YZ t bs tx msg fence first other/\ YnO t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Name Mem More(w&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s w item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&_&Slot& (_&Eq) &_&Room&_).
rewrite Name in Slot;injection Slot as<-.
pose proof Group as(h0&_&_&_&Ptr0&_&_&BT&TF&FM&MF&FH&_).
pose proof(Yde s hp h0 H Ptr0)as ->.
assert(Low:w2n world<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
destruct(cache_in_interval s t bs hp top H Top Al Grow Dom Byte world item W Mem Live Place ltac:(lia))as(New&P).
pose proof(owning_interval s t bs tx msg fence first hp top H Top Al Grow Dom Byte pl rows n bo arr log buf BG TG ltac:(intros;apply Mem;lia))as Frame.
split;[exact(Frame other world item Group More)|split].
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ world item Group Group))))).
- exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ world item Group Tables)))))))).
Qed.
End Qcas.
Module QXW.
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
Import QDI QxH Qbeu QFp Qbew Qat QfK QT QcK Qjd Qao Qjt QaU QQ Qac QjS Qzi QdD QbBw Qaq QJ Qaj QfL Qud Qpv QN QG.
Open Scope N_scope.
Import QlU Qkf Qau.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QPE QcaL QaW QcK QfK.
Section Effects.
Variable Reg:S->Prop.
Definition YUV(p:S)lower f:=forall site x args b ls rt v y,reached prologue p site x ->YN site f args ->QJ.entry_call x f args b ls rt ->reached prologue p b(set_locals ls(dec_clock x)) ->evaluate(b,set_locals ls(dec_clock x))=(v,y) ->Yah v ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->Reg y.
Definition Yigg(p:S)lower:=YUV p lower(strlit "move_ether") /\ YUV p lower(strlit "run_precompile") /\ YUV p lower(strlit "emit_transfer_log").
Theorem Yigh(p z:S)r lower: (forall x y,mapped x ->YlP x y ->Reg x ->Reg y) ->mapped p ->Reg p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z ->Yigg p lower ->Reg z.
Proof.
intros Frame Mp Init Run Flow Time(Move&Dispatch&Emit).
assert(Check:Yel YHj prologue=true)by(vm_compute;reflexivity).
set(Tracked:=Yifv Reg).
assert(Data:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(Yify Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(Yifx Reg Frame)as Force.
refine(Force z(Yu9 prologue p Tracked Data YHj _ Mp _ Check p r z(reached_root _ _)(Yifw Reg p Mp Init)Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(Yifw Reg y(YI _ _ _ _ Body Mx)_).
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Writer:YUV p lower f)by(destruct(Y5F f Name)as[->|[->| ->]];assumption).
exact(Writer site x args b ls rt v y At Here Enter Visit Body Good ltac:(lia) (Force _(Data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))).
Qed.
End Effects.
End QXW.
Module Qwg.
Import QcaJ QcZn Qew QbW QcF Qtk.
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
Import QDI Qbez QxH QFp QbnA Qat Qci Qag Qch Qaw QcK Qan Qao QaG Qah Qcg QgF QQ Qgk QU5 QdD Qaf Qaq QJ QfL Qpv QY QN QG Qkp Qtk.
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
Import QDI QxH Qbeu QFp Qbew Qat QT Qag Qch QcK Qjd Qao Qjt QaG Qah QQ Qac QjS QdD Qaf Qaq QJ QfL Qud Qpv QY QN QG Qkp.
Open Scope N_scope.
Import QlU Qkf Qau.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import Qcas QZ Qb3k Qvm Qmq Qat QbW QXW QxR Qqi Qj2 QaQ QcF.
Section Dispatch.
Variables(bo arr pl rows n bs cell msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Definition live_child_cache(start:S) (s:S):= (YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)) /\ YnO s bs pl rows n bo arr tx log buf msg fence first/\process_cache_exit start s bs arr tx msg fence first packet.
Theorem dispatch_cache_writer input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=live_child_cache start in reached QG.entry_call start prologue p ->YE p child ->YH child ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YUV Reg p lower(strlit "run_precompile").
Proof.
intros D start Reg Root Ev Fr BsLo ArrLo site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
assert(A:YE x child).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhM)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(ws&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n ws<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_& (_&_&_&tab&_&_&_&_&Value&Span&_) & (_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(YZV x y(strlit "run_precompile")args YhM ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
assert(SB:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Range:YgD en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yab _ _ _ D)as Base.
assert(Pure:Yg2 YhM=true)by(vm_compute;reflexivity).
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base) (YhM,en)Hit Pure _ _ Run(Y1d r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Below;exact(Ygx4 input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim Above Below Run Flow). }
assert(All:forall key,List.In key Yro ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yap _ _ Cl(YhM,en)C B _ _ Run). }
destruct(packet_interval start en y hp top bs pl rows n bo arr tx log buf msg fence first packet owns ws Ptr End Align Span Dom Byte(All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto)) (All(strlit "ws")ltac:(cbn;tauto))W Mem Tables Cold Cache)as(Group&New).
split;[split;[exact Group|]|exact New].
destruct Cold as(w0&q0&_&_&_&_&Own).
refine(proj2(Yenj en y bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first hp top(w2n ws) (Ynh w0 q0 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) (or_introl(YkT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)) (path_mapped _ _ _ _ M Hit) (conj Own Registered)Ptr End Align Span Le ltac:(lia)ltac:(lia)_ Dom Byte Mem)).
intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:apply All;cbn;tauto.
- refine(Yap(strlit "bal_accounts")YhK _(YhM,en)C _ _ _ Run);vm_compute;reflexivity.
- refine(Yap(Yaf false)YhK _(YhM,en)C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Dispatch.
End Qwg.
Module Qcat.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Qb4E Q7y QSP QjA QcF QT QG QQ QJ Qaf Qac Qar Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3r Qb3q Qai Qd2 Qan Qg5 Qhu QY QU.
Import panProps.
Import Qb3p Qah QjQ.
Import finite_map.
Import string.
Import mlstring.
Import QbC QER Qb4G QdZ Qv4 Qbs.
Import panLang.
Import Qgk QZH Qb3s Qdu Qb4F Q5v QZG Qau Qa7.
Local Opaque evaluate Yi guestAst.
Import QcHJ QcGt Q5v QbLg QcGu.
Local Abbreviation getter:=(Yh guestFn_get_account).
Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en key world:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->w2n world<=w2n arr+128 ->w2n world<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en -> (forall a,watch a ->w2n world<=w2n a) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) ->Ya en(strlit "addr")key ->Yca 20 owns key ->Yeoe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Y9t getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet sub x world D Origin At Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(Range a W);destruct(Covered a W)as(b&len&O& [_ BoundA]);pose proof(Fits b len O).
destruct Kind as[->| ->].
+apply(YkD x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEA x z a v C);[|exact Ev].
apply(YEQ input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem transfer_read_frame(body:prog 64)world input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YWF body ->Ye9 Yl5(phrase_tree_check YUO Y9w 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->exists b len,owns b len/\YA b len a) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yeoe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->commit_rows en tx fence ->commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybz;right;right;right;right;right;auto. }
assert(Empty:Yeoe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)body).
{ split.
- intros site f args x child ls rt r z Pick Visit Here Enter call Ev Flow Cut0 R.
exact(conj(proj1(proj1 Updates site f args x child ls rt r z Pick Visit Here Enter Ev Flow Cut0 R))(fun _ E=>False_rect _ E)).
- intros p x z v Kind To Ev End Reg.
exact(conj(proj1(proj2 Updates p x z v Kind To Ev End Reg))(fun _ E=>False_rect _ E)). }
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a ->memory u a=memory en a).
refine((fun out=>conj(proj1(proj1 out))(conj(proj1(proj2 out))(proj2(proj1 out))))(Yeoi en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)body Checked(fun s=>commit_rows s tx fence/\W s)mid val _ _ _ Me Run Cut Empty Init(conj Storage(fun _ _=>eq_refl)))).
- intros s z h top Reg Frame(Q&Words).
split.
2:{ intros a Seen;rewrite<-(Words a Seen);apply(table_older_words _ _ _ _ Frame).
destruct(Before a Seen)as(b&len&O& [_ BoundA]).
destruct(proj1 Reg)as(h0&os&fs&wm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
pose proof(Fit b len O);lia. }
exact(YP8 s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R((S&h&Ptr&A) &Words).
split.
2:{ intros a Seen;exact(eq_trans(proj2(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R)a Seen)(Words a Seen)). }
destruct(Yep1 body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YPX z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg(Q&Words).
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&Keep).
split;[|intros a Seen;exact(eq_trans(Keep a Seen)(Words a Seen))].
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x world D Root To Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YRc z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YPX z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YVN x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkD x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEA x z a v Code);[|exact Ev].
apply(YEQ input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End Qcat.
Module Qcau.
Import Qad QaP.
Import alignment.
Import Qa7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhb Qaa Qab QN Qar Qau Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcC.
Import Qoh ProtectedGlobal QZ.
Import pan_commonProps.
Import list.
Import Qcar QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QxR Qqi Qat Qbs.
Import QcHQ Qoh QcC Qaa QZ.
Lemma live_placed_message_write(s t:S)bs hp top world item msg i:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->i<=168 ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) -> (forall b len,YV item b len ->YU msg 176 b len) ->Yaz s world item ->Ych s world bs ->Yaz t world item/\Ych t world bs.
Proof.
intros H Top Al Span Before Room Off W D B Keep Gap(h&Ptr&_&_&Low&Ready) (lo&hi&Min&Forest).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
pose proof Ready as(_& (_&Slot) &_&Earlier&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
split.
- exists top;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(YiR s t hp top world item Ready(proj1 Span)W D B _).
intros b len a Reg Cell;apply Keep.
+pose proof(YlB s hp world item Low Ready b len Reg);unfold YA in Cell;lia.
+intros E;apply(f_equal w2n)in E;unfold YA in Cell.
destruct Reg as[(-> & ->)|Seg];[lia|destruct(Gap b len Seg);lia].
- exists lo,hi;split;[exact Min|].
apply(YrD s t world bs lo hi(Yq item)Forest Eq Earlier).
intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia].
Qed.
Theorem packet_cache_message_write(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet i:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->i<=168 ->i<>152 ->i<>160 ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->YnO s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->YnO t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Span Off AA AK W G D B Keep(world&item&Gaps&Place&Live&Journal&Group) (w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Group as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr;auto);subst h.
destruct(live_placed_message_write s t bs hp top world item msg i H Top Al Span ltac:(lia)ltac:(lia)Off W D B Keep(fun b len Seg=>proj2(proj2(Gaps b len Seg)))Live Place)as(New&P).
destruct(live_placed_message_write s t bs hp top w q msg i H Top Al Span ltac:(lia)ltac:(lia)Off W D B Keep MsgGap L Placed)as(NewQ&PQ).
split.
- exists world,item;refine(conj Gaps(conj P(conj New(conj Journal _)))).
exact(Yhov s t bs tx msg fence first _ hp top i Off AA AK Group(or_introl(or_intror(conj eq_refl eq_refl)))H Top Al Span G D B Keep).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart(Yhov s t bs tx msg fence first owns hp top i Off AA AK Tables Region H Top Al Span G D B Keep)))))))).
Qed.
End Qcau.
Module Qcav.
Import Qx1.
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
Import QaC Qat QT QU Qdw QcGt QbS Qan Qah QQ Qac Qai QdZ QbC QJ QYi QY4 QEP QcZx Q5v QcHH QcF QjA QcHJ QcGu QY QN QG QEJ QbMY Q2A Qd2 Qcu.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.
Theorem Yigi input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yca 20 owns sender ->Yca 20 owns recipient ->YbC en log ->YbV bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->Yaw t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo InitialRows Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ynz en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->YbC u log).
{ intros b u At;destruct Names as(A&B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold Ybz;right;right;right;right;right;auto).
refine(proj2(proj1(proj2(Yhof en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _(fun _=>False) (fun s=>commit_rows s tx fence/\Yaw s)lower ret _ Me(conj InitialRows Links)Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun _ E=>False_rect _ E)_ Run Cut)))).
- intros x z h top _ R Frame Upper(C&W);split.
+exact(YP8 x z bs tx msg fence first owns h top(proj1 R)Protect Frame C).
+exact(Yut x z bs tx msg fence first owns h top(proj1 R)Frame W).
- intros b u v value[->| ->]At Body Time Reg(Rows&Held).
+assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct(YPS en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value key D U P Nib Sponge Bl Arr Floor O To Body Time Room(fun _ E=>False_rect _ E)Sub(fun _ E=>False_rect _ E)Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Body Time Room(fun _ E=>False_rect _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&End&W).
refine(conj End(conj(conj Next _)W)).
exact(proj1(YiLl getter(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value(fun _=>False)D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)To Body Time Room Sub(fun _ E=>False_rect _ E)Updates(YiLn _(or_intror(or_introl eq_refl))u lower bs tx msg fence first owns key(path_mapped _ _ _ _ M To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Addr Operand)Reg Held)).
+assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct(YL7 en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand);destruct Geo as(BL&LB&BA&AT&AF);destruct(J _ u At)as(Ju&Cap).
destruct(YifK u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value(path_mapped _ _ _ _ Me At)Addr Operand Sub Room BL ltac:(lia)ltac:(lia)ltac:(lia)Ju Cap Reg Rows Body Held)as(Next&End&L).
exact(conj End(conj(conj Next L)(fun _ E=>False_rect _ E))).
Qed.
End Qcav.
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
Import QfR QZ QT QbFo QcK QfX Qhj Qaa QbL Qao Qam QaG QbK QaU QQ Qac Qbn QdD Qaq QJ QaW Qab Qaj QEP QbFr QcF QjV Q9k QY QN QS6 Qkp QbAl QzL Qae Qbs Qcu Qf0 QJI Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Transfers.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@YbB F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
  Definition Yigj(Inv:state 64 F->Prop):= (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y) /\ (forall x y hp q r,mapped x ->table_heap_frame x y hp hp -> (q=Yh guestFn_frame_exception \/globals y=globals x) ->evaluate(q,x)=(r,y) ->Inv x ->Inv y).
Definition Yigk(Inv:state 64 F->Prop) (s:state 64 F)lower:=forall en,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->lower<=clock(snd(evaluate(prologue,en))) ->reg en ->forall site f args x body ls rt r z,YfZL f=true ->YN site f args ->reached Yvw(YD1 en msg)site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->lower<=clock z ->reg x ->Yaw x ->reg z ->Inv x ->Yaw z/\Inv z.
Theorem Yigl(Inv:state 64 F->Prop)(s t:state 64 F)child rec ret lower(watch:word 64->Prop):watch(msg+n2w 104)%w -> (forall a,watch a ->w2n a+8<=w2n packet \/Ye3 child rec a) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YE s child ->YH child ->empty_word s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yj s msg 104=Word(n2w 0) ->Yj s child 112=Word msg ->YfZU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s lower ->Yigj Inv ->Inv s ->Yigk Inv s lower ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->Yaw s ->reg t/\Yaw t/\Inv t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros CodeCell Safe M Owned Room Active Fr Empty Cur Low Gap Zero Link Sites(Data&Heap)Seed Actions Run Time Init Links.
set(G:=fun x:state 64 F=>reg x/\(forall a,watch a ->memory x a=memory s a) /\Yaw x/\Inv x).
assert(Initial:G s)by exact(conj Init(conj(fun _ _=>eq_refl) (conj Links Seed))).
assert(Same:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W&V&IX);split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a K))|split;[exact(Ycb x y E V)|]].
exact(Data x y(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)IX). }
assert(Scratch:forall q(x y:state 64 F)r,mapped x ->Yesp x y ->(q=Yh guestFn_frame_exception \/globals y=globals x) ->evaluate(q,x)=(r,y) ->(forall a,Ye3 child rec a ->memory y a=memory x a) ->G x ->G y).
{ intros q x y r Mx(Keys&Words)Kind Ex High(R&W&V&IX).
destruct(evaluate_invariants _ _ _ _ Ex)as(Dom&_&Byte&_).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[refine(Yhp x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Mx R Owned Room Frame _ _);apply Keys;cbn;tauto|].
split;[|exact(conj(Yut x y bs tx msg fence first owns hp hp(proj1 R)Frame V)(Heap x y hp q r Mx Frame Kind Ex IX))].
intros a K;refine(eq_trans _(W a K));destruct(Safe a K)as[B|A];[apply Words;destruct(Fits _ _ Owned)as(_&_&Hi);lia|exact(High a A)]. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->G x ->G y).
{ intros x y Mx Eq Dom Byte(R&W&V&IX);pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(Data x y Eq Dom Byte IX)as IY;injection Eq as Mem Gl.
assert(H:table_heap_frame x y h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(Yhp x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mx R Owned Room H _ _);now rewrite Gl|split;[intros a K;rewrite Mem;exact(W a K)|exact(conj(Yut x y bs tx msg fence first owns h h(proj1 R)H V)IY)]]. }
destruct(YVb s t ret(proj1 M)Run)as(en&z&before&last&Entry&C&At&Path&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Men.
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->Yah r ->G z).
{ intros r Ev Good;assert(LinkEn:Yj en child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yj z child 112)Entry)Link)).
assert(Aen:YE en child)by(change(YE(Yl en)child);now rewrite Entry).
assert(Den:memaddrs en(child+n2w 112)%w)by(exact(Ycm en child 112 Men Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq Yvw Yk5):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Yvw Yk5)(YD1 en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YYD en child msg Aen Den LinkEn)|reflexivity]]. }
assert(Pre:reached prologue en Yvw(YD1 en msg))by(eapply reached_child;[exact Both|constructor]).
refine(YfZM en z child msg r G Men Aen Den LinkEn Move _ _(Same s en Entry Initial)Ev Good).
- intros x(_&W&_);unfold Yj;rewrite(W _ CodeCell);exact Zero.
- intros site f args Q Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(YaP _ _ _ _ At)as PrologueTime;rewrite Run in PrologueTime;cbn[snd]in PrologueTime.
pose proof(proj1 Px:reg x)as Rx.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Pre(YbI _ _ _ _ _ _ _ _ _ Visit Here Enter)))as Nested.
pose proof(YaP _ _ _ _ Nested)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx)as((Ry&Keep) &Logs).
split;[exact Ry|split;[intros a K;exact(eq_trans(Keep a K)(proj1(proj2 Px)a K))|]].
exact(Actions en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx(proj1(proj2(proj2 Px)))Ry(proj2(proj2(proj2 Px)))). }
assert(Work:G before/\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before).
{ destruct Path as[(v&Ev&Done&E)|(err&handler&Ev&Err&E&Hcode&Catch)].
- split;[exact(Same z before E(Body _ Ev Logic.I))|].
split;[rewrite(f_equal(@globals _ _)E:globals before=globals z),(proj2(Ycyj en z _ C Ev)),(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur|].
change(mapped(Yl before));rewrite E;exact(YI _ _ _ _ Ev Men).
- destruct(Yh5 handler before err Hcode Err Catch)as(v&ls&u&rv&_&Arg&Hand&Res).
set(h:=set_locals ls(dec_clock handler))in*.
assert(Eh:Yl h=Yl z)by exact E.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite Eh;exact(YI _ _ _ _ Ev Men)).
pose proof(Ycyj en z _ C Ev)as(A&K).
assert(Ah:YE h child)by(unfold YE;rewrite(f_equal(@globals _ _)Eh:globals h=globals z),A,(f_equal(@globals _ _)Entry:globals en=globals s);exact Active).
assert(Kh:FLOOKUP(globals h)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eh:globals h=globals z),K,(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur).
assert(Em:empty_word h)by(change(empty_word(Yl h));rewrite Eh;refine(YtF _ en z _ _ _ Ev);change(empty_word(Yl en));now rewrite Entry).
pose proof(Yesw h u child rec v rv Mh Em Ah Kh Fr Low Gap Arg Hand)as Foot.
split;[apply(Same u before Res);exact(Scratch _ h u _ Mh Foot(or_introl eq_refl)Hand(proj2(YoS h u child rec v rv YrQ handler_catalog_keys Mh Em Ah Kh Fr Gap Arg Hand)) (Same z h Eh(Body _ Ev eq_refl)))|].
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YMp h u child rec rv(proj1 Mh)Ah Kh Hand)))|].
change(mapped(Yl before));rewrite Res;exact(YI _ _ _ _ Hand Mh). }
destruct Work as(Gb&Kb&Mb);enough(G t)by exact(conj(proj1 H)(conj(proj1(proj2(proj2 H)))(conj(proj2(proj2(proj2 H)))(proj1(proj2 H))))).
apply(Same last t End).
destruct(YK6 before last rec ret Kb Tail)as(Gl&Stores).
apply(Scratch Y6u before last(Some(panSem.Return ret))Mb);[|exact(or_intror Gl)|exact Tail| |exact Gb].
2:{ intros a A;destruct Stores as[E|(_&Keep)];[now rewrite E|exact(Keep a(proj2 A))]. }
split;[intros;now rewrite Gl|].
intros a LowA;destruct Stores as[E|(_&Writes)];[now rewrite E|apply Writes;intro Eq;subst a].
destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top.
rewrite Yo in LowA by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Transfers.
End Qcaw.
Module Qcax.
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
Import QajD QfW QaD QT QU QQ QaWZ Qac Qab Qaj Qaf QJ Qbl QN Qa2b Qae Qbs Qak QajE Qaz Qad.
Module Receiver.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add") [panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit") [Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")] (Seq(Ydal(strlit "r")) (Seq add_amount(Seq(Ydaj(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)], (Yh guestFn_u256_add,fields)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yigm {F}(s t:state 64 F)(R:state 64 F->Prop)ret: (forall u v,Yl v=Yl u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->mapped s ->R s -> (forall ls rt last v,entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) -> (forall en last v,reached receiver_balance_suffix s commit en ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YRQ _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)as(vs&body&ls&shape&value&loaded&finish&Args&Lookup&_&ReadRun&AtCopy&Tail& ->).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(YaE(Ydal(strlit "r"))_ before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(Ydan before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaE add_amount _ copied finish ret eq_refl Suffix)as(sum&Add&Rest).
destruct(Ydi copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YJ _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@YtP F 8(strlit "u256_add")eq_refl vals fn ls' sh L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yx sum=Yx copied).
{ change(Yx(Yl sum)=Yx copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YEY];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUL copied sum(strlit "nb")(strlit "u256_add")_ _ _ _ ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(YaE(Ydaj(strlit "r"))_ sum finish ret eq_refl Rest)as(updated&Write&CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yy)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(Ydap sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1&_&E1&_).
destruct(evaluate_invariants _ _ _ _ Write)as(D2&_&E2&_).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yac hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yn;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(Ydak sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yy);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YI _ _ _ _ Write(YI _ _ _ _ Add(YI _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaE commit_receiver end_return updated finish ret eq_refl CommitTail)as(saved&Committed&Return).
apply YpX in Return;subst finish.
destruct(Ydi updated saved None(strlit "modify_state_commit")_ Committed)as(proc&locals' &result_shape&res&final&Entry&Call&Exit&_).
pose proof Entry as(argv&_&Look&_).
pose proof(Yak updated _ _ _ _ _ _ _ _(YJ _ _(proj1 Map)_ _ AtCommit) (proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End Receiver.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qagf QT QU QbMZ Q62 QaN QQ Qac QdH Qaj Q4M Qaf Qaq QJ QbD QY QN Qak.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target YdaU[]move=Some receiver_balance_suffix/\ YdaU receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate.
Import QbMX QajG Qbs Qae Qad QcK QfH.
Import alignment.
Local Example move_writer_decls:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\ YeV(strlit "acct_copy")=true/\YeV(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QjN Qab.
Local Opaque Yi.
Theorem Yign {F}(en t:state 64 F)(R:state 64 F->Prop)ret:mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) -> (forall p args,YN p getter args ->YcQ move en R p getter args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check&Mark&Call).
destruct(Yg9 _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s&last&Path&Found&_&Suffix).
assert(Live:R s).
{ refine(Ydac en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydb7 en pre R M Init Same Read At)as Before.
destruct(Ydb8 en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfsg u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdTZ u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(YbI _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Receiver.Yigm s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(reached_trans _ _ _ _ _ _ Found At)). }
destruct(Ykm _ _ _ _ _ Path _ _ Suffix)as(done&Back&Frame);rewrite Run in Back;injection Back as<-.
exact(Same last t(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qcax.
Module QQO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhb Qab QN Qar Qau Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcC.
Import ProtectedGlobal.
Import pan_commonProps.
Import list.
Import Qcar QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QxR Qqi QZp Qat Qbs.
Import QxQ.
Lemma live_placed_at_open(s t:S)bs hp top world item:table_heap_frame s t hp top ->w2n bs<=w2n hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yaz s world item ->Ych s world bs ->Yaz t world item/\Ych t world bs.
Proof.
intros Frame Bound W(h&Ptr&A&Cap&Low&Ready)Place.
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(placed_cache_frame s t hp top hp bs world item Frame(N.le_refl _)W Ready Place Bound)as(New&Placed).
split;[|exact Placed].
destruct Frame as[Before After Align Bounds Bs Ts D B Keep].
exists top;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(YiR s t hp top world item Ready(proj1 Bounds)W D B _).
intros b len a Reg Cell;apply Keep.
pose proof(YlB s hp world item Low Ready b len Reg);unfold YA in Cell;lia.
Qed.
Theorem packet_cache_open(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet:table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YnO s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->YnO t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Frame W(world&item&Gaps&Place&Live&Journal&Group) (w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Group as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(live_placed_at_open s t bs hp top world item Frame ltac:(lia)W Live Place)as(New&P).
destruct(live_placed_at_open s t bs hp top w q Frame ltac:(lia)W L Placed)as(NewQ&PQ).
split.
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(YtW s t bs tx msg fence first _ hp top Group Frame))))).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart(YtW s t bs tx msg fence first _ hp top Tables Frame)))))))).
Qed.
End QQO.
Module Qcay.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qau Qog Qar Qfq Qae QaC QaT Qa7 QU QQ QN QT QJ QZ QaP QaQ QaE Qiq Qdr QcF Qab QHZ QHn QdZ QbS.
Import panLang.
Import Q5v QEJ Qbs.
Import QNh QjQ Qb3 QcC Qmq Qoh Qhb QhU Qwg QxR Qfk Qcr Qag Qdw QbLg Qvm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcat QcGt QjA Q7y Qd2 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Theorem transfer_leaf_cache input ctxt s0 k lower p(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p s ->lower<=clock t -> ((p=commit/\YbC s log) \/ (p=getter/\wrapper_packet_origin start lower getter s msg packet)) ->mapped s ->Ya s(strlit "addr")key ->Yca 20 owns key ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbV bs tx log bo arr floor ->commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Live s ->commit_rows t tx fence/\Live t.
Proof.
intros D Start U P Root Time Kind M Addr(KeyFit&Query)Owned Room(BL&LB&BA&AT&AF)Rows Run((Tables&Catalog) & (w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Ynh w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:YZ s bs tx msg fence first R).
{ exact(YiM s bs tx msg fence first owns _ Tables(YiM s bs tx msg fence first X other Group Extra)). }
assert(Q:Yca 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b&len&O&C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YA b len a/\ ~(w2n log<=w2n a<w2n log+YP)).
assert(Sub:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len).
{ intros b len[B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len/\YA b len a).
{ intros a(_&b&len&O&C&_);exists b,len;auto. }
assert(Post:commit_rows t tx fence/\ YbB t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\ forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> &J&Cap)|(-> &Origin)].
- exact(Yfq8 s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret M Addr Q Sub Room(fun a Seen=>or_intror(Cover a Seen))ltac:(intros a(_&_&_&_&_&Outside);exact Outside)BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap(conj Full Catalog)Rows Run).
- destruct Work as(Front&_&_&nib&Nib&Early).
assert(Order:Ybc start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w D U P Order Front ltac:(lia)ltac:(lia)ltac:(lia)Origin Root(fun a Watch=>proj1 Watch)Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret(or_intror(or_introl eq_refl))nonce_getter_checked D U P Order Front ltac:(lia)Origin Root Run Time Room Cover Sub(ex_intro _ key(conj Addr Q))Updates(conj Full Catalog)Rows). }
destruct Post as(Next& (New&Cat) &Keep).
split;[exact Next|].
pose proof New as(top&_&_&_&After&Al&Limit&_).
destruct(YhV p s t(w2n h)ret(proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity) (ex_intro _ h(conj H(conj(N.le_refl _)Max)))Run)as(top' &Ptr&Grow&_).
unfold Yn in After;rewrite After in Ptr;injection Ptr as<-.
assert(Stable:Ych t w bs).
{ exists lo,hi;split;[exact Min|].
apply(YrD s t w bs lo hi(Yq item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply YkT|].
unfold YA;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cache:Yaz t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(YiR s t h top w item Ready Grow(Yap _ _(proj1 ws_pointer_after_init) (p,s) (proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)_ _ Run)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YtS s h item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YA in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split;[split;[exact(YdZ t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)|exact Cat]|split].
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(YdZ t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(YdZ t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End Qcay.
Module Qcaz.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbs QQ QN QT Qao.
Open Scope N_scope.
Import QcF Qaj QbMi Qab QaW Qaq QcK QJ Qaf QY QfH QdH Qak Qac Qae Qad QU.
Import panProps.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Example Yhoe:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeV(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Import Qcax QQO Qwg QXW QxR Qch QdD.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcay QbMY Q2A QcHJ Qdw QbLg QjA Qai QdZ Qvm Qat QG.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Strong s:=(commit_rows s tx fence/\Live s).
Definition move_seed(s:S):=commit_rows s tx fence/\ exists sender recipient,Ya s(strlit "sender")sender/\Ya s(strlit "recipient")recipient/\ Yca 20 owns sender/\Yca 20 owns recipient.
Theorem transfer_seed_return input ctxt s0 k(en t:S)lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start move en ->wrapper_packet_origin start lower move en msg packet -> (forall s,reached move en commit s ->YbC s log) ->YbV bs tx log bo arr floor ->mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init(Rows&sender&recipient&Sender&Recipient&QS&QR).
set(R:=fun x:S=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu(Initial&Ru&Cold&Cache)Frame W Names Ix.
split.
{ destruct Cold as(world&item&_&_&_&_&Tables).
exact(YP8 u v bs tx msg fence first _ h top Tables(or_introl(YkT _ _ _ _ _ _ _ _ _ _ _))Frame Initial). }
split;[exact(Yhp u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(YaP _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YPS en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YL7 en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
assert(Route:(b=commit/\YbC u log) \/ (b=getter/\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl(Journal _ At))].
destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower b u v key value D Start U P(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)Route(path_mapped _ _ _ _ M At)Addr Operand Owned Room Geo(proj1 State)Ex(proj2 State))as End.
apply(Intro v(YI _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(Yign en t R ret M(Intro en M(conj Rows Init))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y _ args body ls rt r C(proj2 Yhoe)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 Yhoe)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbI _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
Definition move_seeds(p:S)lower:=forall site x args ls rt v y,reached prologue p site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args move ls rt ->reached prologue p move(set_locals ls(dec_clock x)) ->evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->Live(set_locals ls(dec_clock x)) ->move_seed(set_locals ls(dec_clock x)).
Lemma move_writer_from_seeds input ctxt s0 k(p:S)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet -> (forall s,reached prologue p commit s ->YbC s log) ->YbV bs tx log bo arr floor ->mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->move_seeds p lower ->YUV Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(YJ _ _(proj1 Mp)_ _ At)as C.
assert(B:b=move)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcN x y(strlit "move_ether")args move ls rt r C ltac:(vm_compute;reflexivity)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move(set_locals ls(dec_clock x))msg packet).
{ destruct Origin as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P(reached_trans _ _ _ _ _ _ Root Visit)O(fun s Path=>Journal s(reached_trans _ _ _ _ _ _ Visit Path))Geo(path_mapped _ _ _ _ Mp Visit)Owned Room Run Time Init(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.
End Qcaz.
Module QF2.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qat QZ QT QcK Qjd Qaa Qao Qjt Qbj QaG QQ Qac Qbn QdZ Q5F QJ QcHI Qab Qcav Q5v QcF QjA QcHJ QcHK QN Qae Qbs.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Import Qwg Qcaz Qvm QbLg Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Definition transfer_fields(s:S)msg tx fence frame owns:=commit_rows s tx fence/\Yj s frame 112=Word msg/\ (exists src,Yj s msg 16=Word src/\Yca 20 owns src) /\ (exists dst,Yj s msg 32=Word dst/\Yca 20 owns dst).
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma transfer_fields_move(p:S)child lower:mapped p ->YE p child ->YH child ->Live p ->transfer_fields p msg tx fence child owns ->move_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p lower.
Proof.
intros Mp Ap Fr(RegP& (world&item&_&_&_&_&Tables) &_) (Rows&LinkP& (src&From&QS) &dst&Dst&QD)site x args ls rt v y Caller Here Enter At Run Time Init.
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycm p child 112 Mp Fr ltac:(lia)eq_refl)).
destruct(Yhoh p x site args move ls rt child msg src dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(_&Sender&Recipient).
set(en:=set_locals ls(dec_clock x)).
split;[|exists src,dst;auto].
pose proof(proj1 RegP)as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(YdaK p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
exact(YP8 p en bs tx msg fence first _ h h Tables(or_introl(YkT _ _ _ _ _ _ _ _ _ _ _))F Rows).
Qed.
Lemma transfer_fields_launch(post launch p:S)hp child:Live post ->table_heap_frame post launch hp hp ->Yl p=Yl launch ->Yj p child 112=Yj post child 112 ->transfer_fields post msg tx fence child owns ->transfer_fields p msg tx fence child owns.
Proof.
intros(_& (world&item&_&_&_&_&Tables) &_)HF Eq Link(Rows&Msg& (src&From&QS) &dst&Dst&QD).
pose proof Tables as(h&_&_&_&Ptr&_&_&_&_&_&MF&FH&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ HF))as E;injection E as ->.
split.
- change(commit_rows(Yl p)tx fence);rewrite Eq.
exact(YP8 post launch bs tx msg fence first _ hp hp Tables(or_introl(YkT _ _ _ _ _ _ _ _ _ _ _))HF Rows).
- split;[exact(eq_trans Link Msg)|].
assert(Keep:forall off,off<=32 ->Yj p msg off=Yj post msg off).
{ intros off Bound;rewrite(f_equal(fun z=>Yj z msg off)Eq:Yj p msg off=Yj launch msg off).
unfold Yj;apply(table_older_words _ _ _ _ HF);rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exists src;rewrite Keep by lia|exists dst;rewrite Keep by lia];auto.
Qed.
End Transfer.
End QF2.
Module Qcb0.
Import Qa0 Qau QaT Qae Qv4 QZG Qcv QbA Qcy QbM Qa7 QcHJ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qat QZ QT QcK Qjd Qaa Qao Qjt QJ Qab Qcav Qcaw Q5v QcF QjA QcHJ QcHK QN Qae Qbs.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Import Qwg Qcaz QbLg QaQ Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QcHJ QF2.
Lemma Yigo(s t:S)bs tx msg fence first owns h top i:YZ s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn s h ->Yn t top ->w2n h<=w2n top ->i<=168 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Own Ptr Top Span Off D B Ts Keep(Storage&bound&Hb&Seed).
destruct R as(h0&os&fs&ws&H&_&_&Bt&Tf&Fm&Mf&First&_&_&_&Tx&_&Gr&_).
unfold Yn in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as<-;injection Hb as<-.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite Yo by(pose proof(w2n_lt h);lia);reflexivity).
split.
{ refine(YEh s t tx fence Storage D Ts _);intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
exists top;split;[exact Top|refine(Yhoi t tx h top _ Span)].
apply(YWB s t tx h Seed D B).
- unfold Yj;apply Keep;[|intros E;apply(f_equal w2n)in E];repeat rewrite Yo in*by(pose proof(w2n_lt h);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Ywo tx_rows)by(unfold Ywo,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya8 s h h q r Rq(YaQ s h r Ready)).
change(Yj s tx 16=Word(Yq q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydn s h r b len Ready Seg)as(L&H).
apply Keep;[lia|intros E;apply(f_equal w2n)in E;destruct Separation;lia].
Qed.
Theorem YvN(s t:S)bs tx msg fence first owns h top i frame(reg:word 64->N->Prop):YZ s bs tx msg fence first reg ->reg fence(w2n first-w2n fence) ->Yn s h ->Yn t top ->w2n h<=w2n top ->i<=168 ->i<>16 ->i<>32 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->Yj t frame 112=Yj s frame 112 ->transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros R Own Ptr Top Span Off S16 S32 D B Ts Keep Link(Q&L&Src&Dst).
split;[exact(Yigo s t bs tx msg fence first reg h top i R Own Ptr Top Span Off D B Ts Keep Q)|].
destruct R as(h0&os&fs&ws&H&_&_&Bt&Tf&Fm&Mf&First&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Eq:forall j,j<=168 ->j<>i ->Yj t msg j=Yj s msg j).
{ intros j Range Diff;unfold Yj;apply Keep;[|intros E;apply(f_equal w2n)in E];repeat rewrite Yo in*by(pose proof(w2n_lt h);lia);lia. }
rewrite Link,(Eq 16 ltac:(lia)ltac:(lia)),(Eq 32 ltac:(lia)ltac:(lia));auto.
Qed.
End Qcb0.
Module QEl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qcc Qqz QcK Qaa Qao QaG QgI QaU QQ QaI Qdj Qfx Qyl Qac Qaq QJ QaW QbD Qq9 Qfi QjA Qfp QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcCv Qcau Qcb0 QF2 Qqi QxR Qwg.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Definition depth_data(s:S):= (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbG s msg) /\ (YnO s bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start s bs arr tx msg fence first packet) /\ transfer_fields s msg tx fence ev addresses.
Lemma depth_data_live(s:S):depth_data s ->live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start s/\ transfer_fields s msg tx fence ev addresses.
Proof.
intros(((Gr&hp&parts&records&zones&old&fresh&index&H&Dir&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX) &_) &Cache&Fields).
split;[split;[split;[exact Gr|]|exact Cache]|exact Fields].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
Lemma depth_data_frame(s t:S):YH ev ->owns fence(w2n first-w2n fence) ->mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->depth_data s ->depth_data t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep((Gr&Ix) & (Cold&Cache) &Fields).
pose proof(proj1 Gr)as(hp&old&fresh&warm&Ptr&Al&Max&_&_&_&Msg&End&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros;apply Keep;[assumption|lia]).
split.
- exact(YHp s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Ms Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)Gl)Dom Byte W).
- split.
+refine(packet_cache_message_write start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom Byte W Cold Cache);intros;now rewrite Gl.
+refine(YvN s t bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte _ W _ Fields);[now rewrite Gl|].
destruct Rec as(_&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold Yj;apply Keep;[intros E;apply(f_equal w2n)in E;repeat rewrite Yo in E by lia;lia|rewrite Yo by lia;lia].
Qed.
Theorem depth_data_calls(en z:S)r:mapped en ->YE en ev ->YH ev ->Yd4 ev ->depth_data en ->owns fence(w2n first-w2n fence) ->evaluate(Ya0,en)=(r,z) ->Yah r ->lower<=clock z -> (forall site f args x body ls rt o y,YEk f=true ->YN site f args ->reached Ya0 en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->depth_data call ->depth_data y) ->depth_data z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:Yea Ya0 en depth_data Ya0).
{ refine(Yhgn en ev msg depth_data M A R C(proj1(proj2(proj2(proj2 Seed)))) (fun s t=>depth_data_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(YbI Ya0 en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_data_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.
End QEl.
Module QSA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPk QaU QJ QQ Qdu QjA QfD Qq9 Qaa Qac QN QT QWs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvy Qaj Qab Qaq Qa2 ProtectedGlobal Qb48 QAU QdH Qb0l Qak.
Import QcQ Qbm Qhl QCc.
Import QZH Qb49 QEl QcD6 Qcb0 Qcau QG Qao Qaa QcK QY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Definition account_data_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t) /\ (forall q g xs u p loc sh o t,YeoZ q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem account_data_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->Yyu f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->account_data_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold Yyu in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YeoY x z f args body ls rt r P lower Yt3 account_leaf 5 M _ _ _ Non(Yeoa f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y2L in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(YenL a A)as[tab ->].
destruct(YSq tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(Ylh tab)(strlit "htab_set")(YnY tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(YbI body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as((Gr&Ix) & (Cold&Cache) &Fields).
destruct(YcN u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y28(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y27 sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YX4 sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbP name _(YbL name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
+exact(YHp sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbP _ _(YbL _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YvN sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YTO input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End QSA.
Module Qcb1.
Import Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC QaL Qbi Qhl QrW Qar Qau Qa0 Qcv QZ Qa7 Qaa QaT QU QbA QaP.
Import lemmas.
Import Qbi QrW Qbk.
Import QYd Qv4 Qdg.
Import pan_commonProps.
Import Qb3V QZG Qb4G Qb4F QDj Qcy.
Definition YA4(side:option bool):=match side with Some true=>block_rows++[YaJ]|Some false=>tx_rows|None=>message_access_rows end.
Definition YLB(side:option bool)(bs tx msg:word 64):=match side with Some true=>bs|Some false=>tx|None=>msg end.
Theorem Yigp {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret peer j kept prior:YZ s bs tx msg fence first owns ->List.In row(YA4 in_block) ->List.nth_error tx_rows j=Some peer ->(match in_block with Some false=>row<>peer|_=>True end) ->Yj s(YLB in_block bs tx msg)(record_offset row)=Word dst ->Yj s tx(record_offset peer)=Word(Yq kept) ->Ybj s prior kept ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall b len a,YV kept b len ->YA b len a ->memory t a=memory s a.
Proof.
destruct in_block as[b|].
{ destruct b;[exact(YemR s t bs tx msg fence first owns true row dst key value ret peer j kept prior)|exact(YemR s t bs tx msg fence first owns false row dst key value ret peer j kept prior)]. }
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Index Different Slot Field Kept M T K V Run.
destruct(Ybo s tx _ fresh peer Tx(List.nth_error_In _ _ Index))as(xs&q&ys&Eq& (_&Sl) &_&Str).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Same:q=kept).
{ apply(Ya8 s hp prior q kept(proj1(proj1 Gr q Iq))Kept);congruence. }
subst kept.
destruct(Ybo s msg _ warm row Warm Member)as(pre&target&post&U& (_&Cell) &_).
cbn[YLB]in Slot;rewrite Slot in Cell;injection Cell as E;subst dst.
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;right;rewrite U;apply in_elt).
assert(Distinct:Yq target<>Yq q).
{ rewrite U,app_assoc,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yq((old++fresh)++pre))(map Yq post)(Yq target)ND).
rewrite<-map_app,Same;apply in_map;apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt. }
pose proof(proj1(proj1 Gr target It))as Rt;pose proof(proj1(proj1 Gr q Iq))as Rq.
intros b len a Seg Cell.
destruct Rq as(Base&Width&Wide&Contents).
destruct(YcF s hp _ _ _ _ Contents Base Wide _ _ Seg)as(L&Len&Hi).
exact(Yk7 s t hp target key value ret Rt Ptr Max M T K V Run b len a L Len Hi(proj1(YfH _ _)(proj2 Gr target q It Iq Distinct)_ _ Seg)Cell).
Qed.
Theorem Yigq {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:YZ s bs tx msg fence first owns ->List.In row(YA4 in_block) -> (match in_block with Some false=>record_offset row<>32|_=>True end) ->Yj s(YLB in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->storage_before s tx fence ->Yj t tx 32=Yj s tx 32 ->storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run(tab&TxName& (Dom&Field) &Root&Below&End)Preserve.
pose proof R as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybo s tx _ fresh peer Tx InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(Yigp s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yj s tx 32=Word(Yq q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(Yq q);split;[rewrite(YDf s t ret M Run)by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold Yej,Yj in*.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem Yigr {F}(s t:state 64 F)bs tx msg fence first owns bound(in_block:option bool)row dst key value ret:YZ s bs tx msg fence first owns ->List.In row(YA4 in_block) -> (match in_block with Some false=>row<>Ywo|_=>True end) ->Yj s(YLB in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YRc s tx bound ->Yj t tx 16=Yj s tx 16 ->YRc t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YWB s t tx bound Seed D B Field);intros item Cell Ready.
exact(Yigp s t bs tx msg fence first owns in_block row dst key value ret Ywo 1%nat item bound R Member eq_refl Diff Slot Cell(YaQ s bound item Ready)M T K V Run).
Qed.
Theorem Yigs {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:YZ s bs tx msg fence first owns ->List.In row(YA4 in_block) ->Yj s(YLB in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\ (forall a,w2n Yy<=w2n a ->memory t a=memory s a).
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T K V Run.
assert(Selected:exists target,List.In target((old++fresh)++warm) /\Yq target=dst).
{ destruct in_block as[[]|];cbn[YLB]in Slot.
- destruct(Ybo s bs _ old row Block Member)as(pre&target&post&U& (_&Cell) &_).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;left;rewrite U;apply in_elt|auto].
- destruct(Ybo s tx _ fresh row Tx Member)as(pre&target&post&U& (_&Cell) &_).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;right;rewrite U;apply in_elt|auto].
- destruct(Ybo s msg _ warm row Warm Member)as(pre&target&post&U& (_&Cell) &_).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;right;rewrite U;apply in_elt|auto]. }
destruct Selected as(target&It& <-).
destruct(proj1 Gr target It)as(Ready&Avoid);split.
- intros b len a O C;destruct(Bounds b len O)as(L&Size&Hi).
exact(Yk7 s t hp target key value ret Ready Ptr Max M T K V Run b len a L Size Hi(proj1(YfH _ _)Avoid b len O)C).
- exact(YMN s t hp target key value ret Ready Ptr Max M T K V Run).
Qed.
End Qcb1.
Module Qcb2.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qau Qar Qfq Qae QaC QaT Qa7 QU QQ QN QT QJ QZ QaP QaQ Qiq Qdr QcF QZG Qab QHZ QHn QbS Qaa Qad.
Import panLang.
Import Q5v QEJ Qbs Qaa.
Import QNh QjQ Qb3 QcC Qmq Qoh Qhb QhU Qwg QxR Qfk Qcr Qag QbLg Qvm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcat QcGt QjA Q7y.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qp8 QaI Qfp QjA QcK QjQ QaQ Qfi QgI QaC Qar Qae QbS Qat Qaa QZ QcF Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qar Qau QaT QU Qae.
Import QEl QF2 Qcb0 QZG Qa7 Qao Qad QSA Qcb1 Qb4F.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbG s msg).
Theorem mark_data(s t:S)side row dst key value ret:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->List.In row(YA4 side) -> (match side with Some false=>record_offset row<>32/\row<>Ywo|_=>True end) ->Yj s(YLB side bs tx msg)(record_offset row)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Scan s R ->Scan t R) ->P s ->P t.
Proof.
intros M Rec Sub Member Diff MarkSlot T K V Run Post(((Tables&Cat) &Ix) & ((w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)) & ((Storage&bound&Hb&Acct) &Link&Src&Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Ynh w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:YZ s bs tx msg fence first R).
{ exact(YiM s bs tx msg fence first owns _ Tables(YiM s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&Bind&_&Gr&_).
destruct(Post R(fun _ _ O=>or_introl O)(conj(conj Full Cat)Ix))as((New&Catalog) &Sep).
destruct(Yigs s t bs tx msg fence first R side row dst key value ret Full Member MarkSlot M T K V Run)as(Keep&High).
split;[split;[exact(conj(YdZ t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)Catalog)|exact Sep]|].
split.
- destruct Live0 as(h0&H&Al&Cap&From&Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Span&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof New as(top&_&_&_&After&Aligned&Limit&_).
destruct(YhV(Yh guestFn_htab_set)s t(w2n h)ret(proj1 M)eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(top' &Pt&Grow&_).
unfold Yn in After;rewrite After in Pt;injection Pt as<-.
assert(Stable:Ych t w bs).
{ exists lo,hi;split;[exact Min|].
apply(YrD s t w bs lo hi(Yq item)Forest Eq Span).
intros a Low HighA;apply(Keep(n2w 88)(w2n bs+80-88));[right;left;left;apply YkT|].
unfold YA;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in From;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cache:Yaz t w item).
{ exists top;refine(conj After(conj Aligned(conj Limit(conj From _)))).
refine(YiR s t h top w item Ready Grow(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_htab_set,s) (proj1 M)eq_refl _ _ Run)Dom Byte _).
intros b len a Reg C;apply(Keep b len);[right;left;now right|exact C]. }
split.
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(YdZ t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(YdZ t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
- assert(Tx:forall j,j+8<=72 ->Yj t tx j=Yj s tx j).
{ intros j J;unfold Yj;apply(Keep tx 72);[left;apply Sub;left;left;right;auto|].
unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
assert(Msg:forall j,j+8<=176 ->Yj t msg j=Yj s msg j).
{ intros j J;unfold Yj;apply(Keep fence(w2n first-w2n fence));[left;apply Sub;left;right;auto|].
unfold YA;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
split.
+split.
*exact(Yigq s t bs tx msg fence first R side row dst key value ret Full Member ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto)MarkSlot M T K V Run Storage(Tx 32 ltac:(lia))).
*pose proof New as(top&_&_&_&After&_);exists top;split;[exact After|].
apply(YPX t bs tx msg fence first R bound top New After).
exact(Yigr s t bs tx msg fence first R bound side row dst key value ret Full Member ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto)MarkSlot M T K V Run Acct(Tx 16 ltac:(lia))).
+split.
*unfold Yj;rewrite High;[exact Link|].
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n Yy)with scratchStart.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*rewrite(Msg 16 ltac:(lia)),(Msg 32 ltac:(lia));auto.
Qed.
End Storage.
End Qcb2.
Module Qcb3.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar Qae Qa0 Qde QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju QlK Qdr QbW QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QIN QkZ QeJ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q57 Qfi Qwj QdZ QeJ QVK QgI Qb3W QbL0 Qj2 QbL1 QbL2 QbL3.
Theorem Yigt {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YbG s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yj s msg 152=Word dst -> (forall h target,Yn s h ->Ybj s h target ->Yq target=dst ->YaC s h target) ->Yca 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbG t msg) /\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros(RunTables&Catalog)Index Bo To Fence Slot Strong Query M T K V Run.
destruct(YfoZ s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final&Frame).
split;[|exact Frame].
set(extra:=fun(top:word 64)parts records zones=>YcI parts records zones packet bytes/\YBO t top parts records zones msg).
assert(After:YVA t bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h ps rs zs=>extra h ps rs zs/\YbG t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto))as Global.
refine(YfoY s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep(Packet&Heat).
destruct(Yfoc s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx(fun r I=>proj1(proj1 Group r I)))as(Bounds&warm&Bind&Unique&Gr).
set(ext:=Yfob owns msg old fresh index)in*.
assert(Q:Yca 20 ext key).
{ destruct Query as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct RunTables as(h&os&fs&ws&H&A&Max&_);unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yfoa s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))Q M T K V Run)as(top&later&Grow&Step&EndDir&Heated&BoundRows&NewGroup&Keep).
exists top,(YwV parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r& [->|I] &Piece)]].
+now left.
+now left.
+right;right;now left.
+right;right;right;exists r;auto.
- split;[exact(conj(proj1(YeYb s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|].
refine(Yemd t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+now rewrite Global.
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h&ps&rs&zs&old&fresh&index&H&D&B&Tx&Group&Rdy&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heated&IX) &Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End Qcb3.
Module Qcb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM QaNo QMd QaNp Qmc Q9r QaNr QaNs.
Import alignment.
Import QaT Qa7 Qv6 Qgg QaL Qau.
Lemma Yigu {F}(s:state 64 F)hp tab size stride arrays:YYM s hp tab size stride arrays ->Yj s tab 72=Word(n2w 0) ->Y0v s hp tab size stride arrays.
Proof.
intros(Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Balance&Range&Bounded&Shape)Zero.
assert(Empty:slots=[]).
{ destruct slots as[|slot rest];[reflexivity|].
destruct Pool as((_&H) &_&Valid&_);change(Yj s tab 72=Word slot)in H.
rewrite Zero in H;injection H as<-;inversion Valid as[|i xs(Positive&_)Rest];subst.
change(0<w2n(n2w 0:word 64)<w2n next)in Positive;change(0<0<w2n next)in Positive;lia. }
subst slots;unfold Yuu in Balance;cbn[length N.of_nat]in Balance;rewrite N.add_0_r in Balance.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(-> &Root&_)|(Positive&root&tag&Routed)].
- change(w2n next=1)in Balance.
assert(E:next=n2w 1)by(rewrite<-(n2w_w2n next),Balance;reflexivity).
subst next;left;exact(conj Lay(conj Head Root)).
- assert(Ne:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Ne in Balance.
right;exists pos,next;split;[|exact(conj Range Balance)].
split;[exact(conj Lay Head)|exists root,live,tag;auto].
Qed.
Theorem Yigv {F}(s:state 64 F)hp row:Ybj s hp row ->Yj s(Yq row)72=Word(n2w 0) ->YaC s hp row.
Proof.
intros(L&Width&Wide&Live)Zero;exact(conj L(conj Width(conj Wide(Yigu _ _ _ _ _ _ Live Zero)))).
Qed.
End Qcb4.
Module QVr.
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
Open Scope N_scope.
Import alignment.
Import Qat Qau Qfq Qae QaL QaC QaT Qa7 QU QQ QN QT QJ QaP Qiq Qdr QcF Qab QHZ QHn QdZ QbS.
Import panLang.
Import Q5v QEJ Qbs.
Import QNh Qwg QxR QbLg.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcat QcGt QjA Q7y.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qp8 QaI Qfp QjA QcK QaC Qae QbS Qat QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT QU Qae.
Import QEl QF2 Qcb0 Qa7 Qao QSA.
Import extra.
Import QaT Qau Qhl QbKc Qcb2 Qcb3 QaL Qcb4 QIu.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem warm_body_data(call z:S)dst actual v: (forall b len,base b len ->owns b len) ->YH ev ->mapped call ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,call)=(Some(panSem.Return v),z) ->P call ->Yzl call msg dst ->Yca 20 owns actual ->P z.
Proof.
intros Sub Rec M D K V Eval Seed(Bind&Free) (Fit&Query).
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z None(Build_record_table 152 20 24 4)dst actual(n2w 1)v M Rec Sub ltac:(left;reflexivity)I Bind D K V Eval _ Seed).
intros R Inc((Old&Cat) &Sep).
assert(Strong:forall hp row,Yn call hp ->Ybj call hp row ->Yq row=dst ->YaC call hp row).
{ intros hp row Ptr Ready Name;apply(Yigv call hp row Ready);now rewrite Name. }
assert(Q:Yca 20 R actual).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b&len&O&C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(Yigt call z bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first dst actual(n2w 1)v R(conj Old Cat)Sep ltac:(apply Inc,Sub;left;left;left;left;auto)ltac:(apply Inc,Sub;left;left;right;auto)ltac:(apply Inc,Sub;left;right;auto)Bind Strong Q M D K V Eval)as(((New&Catalog) &Ix) &_).
exact(conj(conj New Catalog)Ix).
Qed.
End Storage.
End QVr.
Module QUT.
Import QP3 QbKg Qb3g QbAd QbS QjQ Qbb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab QY Qad QVP QaU Qbf Qaj QcY Qdu QbD QWs Qcc Qao QaH QaM Qam QZ QU Qcl Qag QJ Qaq Qac QQ Qbz QG QN QT Qdx Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import Qq9 QaQ QjA QfD Qhk QEj Q1z Qb3e QcK QdH Qb0l Qlf Qae Qxi Qb3f Qbf QbRE QT QFK Qvy Qbz QaG QQ Qac QJ Qaj Qdu QN Qk1 Qak.
Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@YpT f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qk1.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb2 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YpT in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Import QEl Qcb0 Qcau QPk QxR QaW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation Live R:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).
Definition dispatch_phase(en:S) (R:word 64->N->Prop)site f x:= (R=owns/\Y26 site f=true) \/ (exists key top mid,R=Yai owns key top/\YN9 site f=true/\ reached YaL en Yla mid/\reached Yla mid site x/\ Ya mid(strlit "daddr")key/\aligned 3 key/\w2n key+24<=w2n top/\Yfnd mid ev msg).
Theorem phased_dispatch_calls(en z:S)r:mapped en ->YE en ev ->YH ev ->Yd4 ev ->P en ->owns fence(w2n first-w2n fence) ->evaluate(YaL,en)=(r,z) ->Yah r ->lower<=clock z -> (forall gate,reached YaL en YzX gate ->P gate ->Yfnf gate ev msg) -> (forall R site f args x body ls rt o y,dispatch_phase en R site f x ->Yyu f=true ->f<>strlit "memcpy" ->YN site f args ->reached YaL en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YE call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2 Initial))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses s t Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->Yj t ev 112=Yj s ev 112 ->Live R t).
{ intros R Reg s t Ms((Gr&Ix) & (Cold&Cache) &Fields)hp top i Hi AA AK A B Ptr Top Al Span Keys Dom Byte Keep L.
split.
- exact(Yemg s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(YvN s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,R fence(w2n first-w2n fence) ->reached YaL en root initial -> (forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase en R site f x) -> (forall q,extra q=true ->Yea root initial(Live R)q) ->site_invariant_check(fun q=>extra q||Yenc q)(fun q f=>outside_copy f&&mark q f)root=true ->Yea root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(YenI root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(YdA no_reads YhD q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1 Prior)))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YE s ev)by(unfold YE;rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YLH _ _ _ _ _ Run Good)as ->.
destruct(YbRC _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbRB en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3e.Y2z _ _ _ _ Run)as[v V].
destruct(YL0 YX0 Yo7 dispatch_writer_exclusion YaL FEMPTY dispatch_message_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybl _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yn;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbS s t _ _ _ _(Ybh s _ msg(n2w i)Named)V Run))a).
-- unfold Yj;apply(proj2(proj2(YbS s t _ _ _ _(Ybh s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1 Prior)))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yo in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YLH _ _ _ _ _ Run Good)as ->.
destruct(YbRI _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybl _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yn;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(YsW s t _ _(ev+n2w i)%w scratchStart Ms(YdJ s _ ev i SiteEv)ltac:(rewrite Yo by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3e.Y2z _ _ _ _ Run)as[v V].
destruct(YL0 Y5b Yo7 dispatch_frame_nested YaL FEMPTY dispatch_frame_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yj;apply(proj2(proj2(YbS s t _ _ _ _(YdJ s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yo in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Prior)))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YE x ev)by(unfold YE;rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(Yb2 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcN x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(YeiZ x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yac h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(Yl7 h nb)ltac:(pose proof(Fit Max);lia)_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbRR f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yn y hp)by(unfold Yn;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(YhB body(set_locals ls(dec_clock x))a(proj1 Mx) (YbRQ x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(YhB body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx) (YTd x _ _ _ _ _ ev _(proj1 Mx)Cur(YZM ev Rec)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(YbI YaL en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:Yea YaL en P YzX).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1 Prior)))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(YenG s t h o Ms Ptr Max Run Good)as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yac h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Yl7 _ _)ltac:(lia)_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yj;apply Words;right;rewrite Yo by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yac h(n2w 24))in*.
set(R:=Yai owns h top).
assert(Expanded:YZ mid bs tx msg fence first R).
{ refine(Y8u s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1 Prior)))Ptr Top(Yl7 _ _)ltac:(lia) (G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as(((_&Cat) &Sep) &Rest);exact(conj(conj(conj Expanded Cat)Sep)Rest). }
assert(Copied:Yfnd mid ev msg).
{ exact(Yfng s mid ev msg bs tx fence first h owns(proj1(proj1(proj1 Prior)))Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Yla mid site x ->YN9 site f=true ->dispatch_phase en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Yla(fun _=>false)YN9(or_introl Region)To Phase ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)as(((Rt&Cat) &Sep) &Rest).
exact(conj(conj(conj(YdZ last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest). }
assert(Plan:Yea YaL en P YaL).
{ refine(Check owns en YaL copy_leaf Y26 Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End QUT.
Module QWz.
Import QbKg QEj Qcl QaG Qbn Qvy QbKa QbKi QPK QCY Qb3h QPk QUT Qhk QacR QbKf QVr Qaq.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qau Qa0 Qfq QaC QaT Qa7 QU QQ QN QT QJ QZ QaP Qiq Qdr Qbk QcF QER Qac Qab Qb4G QHZ QHn QdZ QbS.
Import panLang.
Import Q5v QEJ Qbs.
Import QNh QjQ Qwg QxR Qag QbLg Qvm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcat QcGt QjA Q7y QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPk QG QT QN QU QQ QJ Qp8 Qce Qaq QaI Qfp QjA QcK QjQ Qak QdH Qfi QgI QaC QfD QbS Qat QZ Qac QcF QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT QU.
Import QEl QF2 Qcb0 Qa7 Qao QSA QCc Qaq Qcb1 Qb4F Qa0 Qbk.
Import extra.
Import Qdo QaT Qau Qhl QCc Qa0 Qbk Qag QbKc QbKZ Qcb2.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem code_mark_data x z body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped start ->reached QG.entry_call start(Ylh transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(YnY transaction_code)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set") (YnY transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&_).
destruct(YBh x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z(Some false) (Build_record_table 40 52 56 8)dst actual(n2w 1)v Mx Rec Sub ltac:(unfold YA4,tx_rows;cbn[List.In];tauto)ltac:(split;discriminate)Slot Dst Key Val Eval _ Seed).
intros R Inc Scan.
exact(proj1(YfnS start x z _ ls rt _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R(fun b len Own=>Inc b len(Sub b len Own))M At KeyAt En Eval Flow Scan)).
Qed.
Theorem address_mark_data x z field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped x -> (field=Qhl.Yti \/field=block_reads) -> (exists key,Ya x(strlit "addr")key/\Yca 20 owns key) ->QJ.entry_call x(strlit "htab_set")(YnY field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros Sub Rec M Cases(key&Name&Fit&Query)En call Eval Flow Seed.
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbG s msg in scan call ->scan z).
{ intros R Inc scan((Old&Cat) &Sep).
assert(Q:Yca 20 R key).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b&len&O&C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(YfnM x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R(fun b len Own=>Inc b len(Sub b len Own))M Cases(ex_intro _ key(conj Name Q))En Eval Flow(conj(conj Old Cat)Sep))as(((New&Catalog) &Ix) &_).
exact(conj(conj New Catalog)Ix). }
destruct(YcN x z(strlit "htab_set") (YnY field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(YBh x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z(Some false) (Build_record_table 8 20 24 32)dst actual(n2w 1)v M Rec Sub ltac:(left;reflexivity)ltac:(split;discriminate)Slot D K V Eval Post Seed).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z(Some true)YaJ dst actual(n2w 1)v M Rec Sub ltac:(apply in_or_app;right;now left)I Slot D K V Eval Post Seed).
Qed.
Theorem read_phase_query(en u a:S)q f args p ls rt tab:mapped en ->YE en ev ->YH ev ->Yj en ev 112=Word msg ->YsE en msg bs ->dispatch_phase msg addresses ev en owns q f u -> (forall b len,base b len ->owns b len) ->Yyu f=true ->f<>strlit "compute_jumpdests" ->YN q f args ->reached YaL en q u ->QJ.entry_call u f args p ls rt ->reached p(set_locals ls(dec_clock u))(Ylh tab)a -> (tab=Qhl.Yti \/tab=block_reads) ->exists key,Ya a(strlit "addr")key/\Yca 20 owns key.
Proof.
intros M A Rec Link Cells[(_&Outer)|(key&top&mid&Ext&Mark&Path&At&Word&Al&Size&_)]Sub Writer Other Here V Enter Inside Read.
- assert(Dom:memaddrs en(ev+n2w 112)%w)by(apply(Ycm en ev _ M Rec);[lia|reflexivity]).
pose proof(Yfnk en u ev msg bs q f args(proj1 M)A Dom Link Cells V Here)as Cold.
change(Yeng q=false)in Cold;unfold Y26 in Outer;rewrite Writer,Cold in Outer.
destruct(bool_decide(f=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
assert(Primary:YZ8 q=true)by(destruct(YZ8 q);auto;discriminate).
destruct(YfnP en u a ev msg bs q f args p ls rt tab(proj1 M)A Dom Link Cells V Here Primary Enter Inside Read)as(key&Named&Lo&Hi).
exists key;split;[exact Named|refine(YfnL bs key owns _ Lo Hi)].
apply Sub;left;apply YkT.
- rewrite Ext;exists key;exact(Yfnz mid u a q f args p ls rt key top addresses tab(proj1(path_mapped _ _ _ _ M Path))Al Size Word At Writer Mark Here Enter Inside Read).
Qed.
Theorem warm_phase_data(en u z:S)q args p ls rt o lower:mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u -> (forall b len,base b len ->owns b len) ->Yyu(strlit "warm_address")=true ->YN q(strlit "warm_address")args ->reached YaL en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yah o ->lower<=clock z ->YE call ev ->P call ->YE en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(Yfo0 q _ args W Outer Here eq_refl). }
unfold YN9 in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Yfny q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Yfnx q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(Yfnb mid u z q key ev p ls rt o lower P(fun _=>False) (proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t dst key ret Sub Rec(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)T K Val Exec Old _ _).
+assert(EvMid:YE mid ev).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfne mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))EvMid Rec At Warm Same Copied Slot).
+rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YsO key top addresses Al Size)].
Qed.
End Storage.
End QWz.
Module Qcb5.
Import Qfp Qaj.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qau Qfq Qae QaC QaT Qa7 QY QN QT Qaf QJ QZ QaP Qiq Qdr QcF Qab QHZ QHn QbS Qaa.
Import panLang.
Import Q5v QEJ Qaj Qbs Qaa.
Import QNh QjQ QhU Qwg QxR Qcr Qag QbLg Qvm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcat QcGt QjA Q7y Qd2 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Q7y QSP QjA QcF QT QG QJ Qaf Qae Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3r Qb3q QcQ Qai Qd2 Qg5 Qhu QY Qbm.
Import panProps.
Import QjQ.
Import finite_map.
Import string.
Import mlstring.
Import Qbs.
Import panLang.
Import Qdu Qb4F Q5v Qau Qa7.
Local Opaque evaluate Yi guestAst.
Import QcGt Q5v QbLg QcGu.
Import QEl QF2 Qcas Qb9n Qb3o Qhk QbIe QaEu Qfx Qdj Qao QcHJ Qb4F Qaa Qd2.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_data input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya0 depth ->Yx depth=Yx after ->reached Ya0 depth YaL en ->reached YaL en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaZ r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YJ _ _ C _ _ Hit)as Code.
destruct(Y4F s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybc(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkT).
pose proof(Y6L input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkD s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
- split;[exact Grt|].
refine(Yenn input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(YdZ s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(YhV after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yap _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YVN s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YPX t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YF6 _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y48 depth s _(YJ _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yo by lia;reflexivity).
split.
-- exact(eq_trans(Yf3h input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros;unfold Yj;apply Keep;rewrite Yo by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Qcb5.
Module Qcb6.
Import Qaq.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qcy Qcv Qau Qa0 Qar Qfq Qae QaC QaT Qa7 QY QQ QN QT QJ QZ QaP QaQ Qiq Qdr QbA QcF QER QZG Qac Qab Qb4G QHZ QHn Qv4 QbS Qaa.
Import panLang.
Import Q5v QEJ Qbs Qaa.
Import QNh QjQ Qb3 QcC Qmq Qoh Qhb Qwg QxR Qfk QbLg.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcat QcGt QjA Q7y QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qp8 Qaq QhH QaI Qfp QjA QcK Q9f Qb3m QjQ Qgf Qa9 Qd8 Qak QdH QaQ Qfi QaC Qar Qae QfD QbS Qat Qaa QZ Qac Qay QcF QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qar Qau QaT Qae Qv4 Qcv QbA Qcy.
Import QEl QF2 Qcb0 Q9f Qb3m Qa9 QZG Qa7 Qao QHe QSA QZH QCc Qaq Qbm QcQ.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem storage_data(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros M Rec Sub Early Tx G D B W(((Tables&Cat) &Ix) & ((w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)) & ((Storage&bound&Hb&Acct) &Link&Src&Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Ynh w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:YZ s bs tx msg fence first R).
{ exact(YiM s bs tx msg fence first owns _ Tables(YiM s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&Bind&_&Gr&_).
set(key:=YD bs)in*;assert(Low:w2n bs+80<=w2n key)by(apply YlJ;lia).
assert(O:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Ord:Yal bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
assert(Frame:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R).
{ exact(YeYl s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R key 52 M(conj Full Cat) (or_intror(conj eq_refl(conj eq_refl Size)))Low ltac:(lia) (or_introl O)G D B W). }
destruct Frame as(New&NewCat).
split.
- split.
+exact(conj(YdZ t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)NewCat).
+refine(Yenl s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix Ord Size G D B W).
exact(conj(YdZ s bs tx msg fence first owns _ Sub Tables)Cat).
- split.
+destruct Live0 as(h0&H&Al&Cap&From&Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Span&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Stable:Ych t w bs).
{ exists lo,hi;split;[exact Min|].
apply(YrD s t w bs lo hi(Yq item)Forest Eq Span);intros;apply W;left;lia. }
assert(Cache:Yaz t w item).
{ exists h;split;[unfold Yn;now rewrite G|].
refine(conj Al(conj Cap(conj From _))).
refine(YiR s t h h w item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a Reg C;apply W;unfold YA in C.
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg);[left|right];lia]. }
split.
*exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(YdZ t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
*exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(YdZ t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
+split.
*split.
-- refine(YEh s t tx fence Storage D ltac:(now rewrite G)_);intros;apply W;right;lia.
-- exists bound;split;[unfold Yn;now rewrite G|].
apply(YWB s t tx bound Acct D B).
++unfold Yj;apply W;right;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
++intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Ywo tx_rows)by(unfold Ywo,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx _ fs _ Bind Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++wm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Avoid).
assert(Same:q=r).
{ apply(Ya8 s h bound q r Rq(YaQ s bound r Ready)).
change(Yj s tx 16=Word(Yq q))in Field;congruence. }
subst q;apply W;destruct(Avoid _ _ _ _ O Seg);[right|left];lia.
*assert(Eq:forall a j,w2n tx<=w2n a ->w2n a+j<dimword 64 ->Yj t a j=Yj s a j).
{ intros;unfold Yj;apply W;right;rewrite Yo by lia;lia. }
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite(Eq ev 112 ltac:(lia)ltac:(lia)),(Eq msg 16 ltac:(lia)ltac:(lia)),(Eq msg 32 ltac:(lia)ltac:(lia));auto.
Qed.
Definition read_set_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(Ylh tab)u ->YN(Ylh tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_data_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->read_set_sites lower body call ->account_data_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(reached_trans _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcN x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjL en z(YD bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
exact(storage_data en z M Rec Sub Early Tx G Dom B W Seed).
Qed.
End Storage.
End Qcb6.
Module QXk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qa5s QaAL QaEo QlN QJ QQ Qdu QjA QfD Qq9 Qae Qac QN QT QWs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QEl Qcb0 Qcau Qkk Qhk Qaq Qao QZ Qbs.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma dispatch_bitmap(en x z:S)site args body ls rt r:mapped en ->YgA en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->reached YaL en site x ->YN site(strlit "compute_jumpdests")args ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow((Gr&Ix) & (Cold&Cache) &Fields).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YbqP _ _ _ Here(or_introl eq_refl)))as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(YnQ 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbUx x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y2Y call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yn z hp)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
- refine(YHp call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(YvN call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yj;apply Keep;right;lia.
Qed.
End Dispatch.
End QXk.
Module QTC.
Import Qaj.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaC Qat QZ QT QcK Qjd Qaa Qao Qjt QJ Qab Qcav Q5v QcF QjA QcHJ QcHK QN Qar Qae Qbs.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Import Qwg Qcaz Qqi Qvm QbLg QaC QaQ Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QF2 QZG Qv4 QGU Qct QbA Qb4F Qae.
Import alignment.
Import lemmas.
Theorem Yigw(s en after:S)bs pl rows n bo arr tx log buf msg fence first packet stop h frame sender target(owns:word 64->N->Prop):YnO s bs pl rows n bo arr tx log buf msg fence first ->YeiA s bs tx fence ->storage_before s tx fence ->Yj s msg 16=Word sender ->aligned 3 sender ->owns sender 24 ->Yj s msg 32=Word target ->sourceBase<=w2n target ->w2n target+20<=w2n bs -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->table_heap_frame s en packet stop ->YZ en bs tx msg fence first owns ->table_heap_frame en after h h ->Yj after frame 112=Word msg ->transfer_fields after msg tx fence frame owns.
Proof.
intros(world&item&_&_&_&_&G)Cold Storage Sender Al Owned Dest Low High Sub Heap Tables HF Link.
pose proof(table_heap_before _ _ _ _ Heap)as Ptr.
assert(Rows:commit_rows s tx fence).
{ split;[exact Storage|exists packet;split;[exact Ptr|]].
exact(YPX s bs tx msg fence first _ fence packet G Ptr(YemP s bs tx fence Cold)). }
pose proof(YkT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)as Prefix.
pose proof(YP8 s en bs tx msg fence first _ packet stop G(or_introl Prefix)Heap Rows)as Next.
split;[exact(YP8 en after bs tx msg fence first owns h h Tables(Sub _ _ Prefix)HF Next)|].
pose proof G as(h0&_&_&_&P&_&_&_&_&_&MG&FH&_).
pose proof(eq_trans(eq_sym P)Ptr)as E;injection E as ->.
pose proof Tables as(h1&_&_&_&P1&_&_&BT&_&_&MF&F1&_&_&_&_&_&_&_&Fit).
pose proof(eq_trans(eq_sym P1)(table_heap_before _ _ _ _ HF))as E1;injection E1 as ->.
assert(Keep:forall off,off<=32 ->Yj after msg off=Yj s msg off).
{ intros off Bound;unfold Yj;rewrite(table_older_words _ _ _ _ HF);[apply(table_older_words _ _ _ _ Heap)|];rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
split;[exact Link|split].
- exists sender;rewrite Keep by lia;split;[exact Sender|].
pose proof(Fit sender 24 Owned);pose proof(w2n_lt h).
split;[lia|intros a(j&J& ->);exists sender,24;split;[exact Owned|]].
unfold YA;rewrite(Yov sender 20 j)by lia.
apply aligned_w2n in Al;change(N.pow 2 3)with 8 in Al.
pose proof(N.div_mod(w2n sender)8 ltac:(lia))as Dh;rewrite Al in Dh.
pose proof(N.div_mod(w2n sender+j)8 ltac:(lia));pose proof(N.mod_lt(w2n sender+j)8 ltac:(lia));lia.
- exists target;rewrite Keep by lia;split;[exact Dest|].
pose proof(w2n_lt tx);split;[lia|intros a A].
destruct(Yyk bs pl rows n log bo arr(BuilderKeyBuffer buf)tx target 20 ltac:(unfold sourceBase in Low;lia)High ltac:(lia)a A)as(b&len&R&C).
exists b,len;exact(conj(Sub b len(or_introl R))C).
Qed.
Lemma Yigx(s t:S)bs tx msg fence first frame owns(extra:word 64->N->Prop):YZ s bs tx msg fence first extra ->extra(n2w 88)(w2n bs+80-88) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros Group Prefix Same Dom Byte(Rows&Link&Src&Dst).
pose proof(f_equal fst Same:memory t=memory s)as Mem.
pose proof(f_equal snd Same:globals t=globals s)as Gl.
pose proof Group as(h&_&_&_&Ptr&A&Cap&_).
split.
- refine(YP8 s t bs tx msg fence first extra h h Group Prefix _ Rows).
constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact A|lia|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem].
- unfold Yj in*;rewrite Mem;auto.
Qed.
End QTC.
Module Qcb7.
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
Import QT QQ QJ QN Qah Qat Qao QdD Qab QY QG QFp Qjd Qbs Qbeu QjS Q0I Qjt Qaf QcK QdH Qch QcIA QdN QcI7 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yigy input ctxt s0 k p z r child rec floor lower bs pl rows n bo arr tx log builder msg fence first(a b:table_instance):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YH child ->scratchStart<=w2n floor ->Yhu p child floor ->evaluate(prologue,p)=(r,z) ->lower<=clock z -> (forall w,w2n floor<w2n w ->Yxs p w) ->YhqW p lower child rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "emit_transfer_log").
Proof.
intros D start Root Fr Lo Fresh Run Time Protect site args x body ls rt v y Here At Enter Body Good Low Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(F:Yhu x child floor).
{ apply(Yuq p x child floor Fr Fresh).
intros w Later.
refine(YYL input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u arg bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u arg bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root At))as C.
destruct(YcN x y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(Fn:body=Yh guestFn_emit_transfer_log)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst body.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(YhqY input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b D M(reached_trans _ _ _ _ _ _ Root Visit)Fr Lo F(Yhw x(set_locals ls(dec_clock x))child rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Prev)Body).
Qed.
End Qcb7.
Module Qcb8.
Import QcaJ QcZn Qew QbW QcF Qtk.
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
Import QDI Qbez QxH QFp Qat Qag QcK Qao QaG QQ QJ QfL Qpv QN QG Qtk.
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
Import QDI QbXE QbXG QxH Qbeu QFp Qbew Qat QT Qag QcK Qjd Qaa Qao Qjt QaG QQ Qac QjS QJ QfL Qud Qpv QN QG.
Open Scope N_scope.
Import QlU Qkf Qau.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import Qbs Qae Qad.
Theorem Yigz input ctxt s0 k(x y:S)child floor rv hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YE x child ->scratchStart<=w2n floor ->Yhu x child floor ->Yn x hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->exists top,table_heap_frame x y hp top/\ (forall key,List.In key[strlit "ws";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
Proof.
intros D start M Reach Fr Ev Lo Fresh Ptr Al Lim Run.
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgMP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Below.
refine(Y06 input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Below _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yo by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
assert(All:forall key,List.In key Yro ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yap _ _ Cl(Yh guestFn_emit_transfer_log,x) (proj1 Mx)Em _ _ Run)).
exists top;split.
- constructor;try assumption;apply All;cbn;tauto.
- intros name[<-|[<-|[<-|[]]]].
+apply All;cbn;tauto.
+refine(Yap(strlit "bal_accounts")YhK _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yap(Yaf false)YhK _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
Qed.
End Qcb8.
Module QV8.
Import Qkp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qoj QaU QaG SiteTracker QbO QY QwG.
Import Qxp QUQ QPW Qag Qch QhK QZ QT Qea Qao Qai QdD Qob Qaf QJ Qab Qcf QN QG Qi7 Qjd Qjt Qfg QQ Qah Qac Qkp Qjz Qng QjS QcP.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT Qah QQ QbO Qac Qai QdH Qaf QJ QY QN QG QZ Qao QaG QdD QjS QcK QcP.
Import Parameters.
Import extra.
Import Qfg Q1p QZE QcK Qxe QFK Qa6.
Import QdH QbE7 QbB3 QbB0 QAA Qea Qo0 Qi7 QbB2 Qai Qcf QcP Qab QbO.
Import Qjd SiteTracker.
Import Q0I Qjt QjS QaG QQ Qdu QdD QG QJ Qaf QN QT QY QaU QUQ Qao Qag Qjz QZ Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qag Qao QG QJ Qaf QN QT QY Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qi7 Qjt QJJ Qau Qat QcU Qcb8 QXW QcaM Q0I Qkp Qch QaU Qbs Qae Qad QbW QcTF QcTG.
Import HostMemory.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yih0 input ctxt s0 k cut x en r fin ev rec(Reg:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start cut ->cut<=clock x ->reached QG.entry_call start Yce x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yl en=Yl x ->evaluate(prologue,en)=(r,fin) ->Yah r ->cut<=clock fin -> (forall s,Reg s ->exists hp,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall s t hp top,mapped s ->table_heap_frame s t hp top -> (forall key,List.In key[strlit "ws";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Reg s ->Reg t) ->YUV Reg en cut(strlit "emit_transfer_log").
Proof.
intros D start U P Seeds Time At Evx Curx Site Frame Run Flow TimeFin Hp Heap.
destruct(Seeds cut(N.le_refl _))as(Setters&Auth&Raw&_).
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiPU input ctxt s0 k x cut D U P(Yiv _ _ Setters) (proj1 Auth)Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YJ _ _ C0 _ _ Site).
destruct(YiPW input ctxt s0 k x cut D U P(Yiv _ _ Setters) (proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YwE;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:Yhu en ev(rec+n2w 16)%w).
{ apply(Yuq x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ydxr start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
destruct(Yj en ev 112)as[msg]eqn:Ptr.
assert(Protect:forall cell,w2n(rec+n2w 16)%w<w2n cell ->Yxs en cell).
{ intros cell Later.
destruct(classic(YiO en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(Yayr en fin ev msg r Even Ptr Run NoErr)as(D1&D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(Yhqw en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->Yek(w2n w)(globals en) ->Yxs en w).
{ exact(Raw x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia.
}
intros site caller args body ls rt v y Hit Here Enter Visit Body Good Cut Init.
assert(F:Yhu caller ev(rec+n2w 16)%w).
{ apply(Yuq en caller ev _ Fr FreshEn).
intros w Later.
refine(YYL input ctxt s0 k en caller site w cut D Site _ _ Hit(ex_intro _ args Here)).
- rewrite Run;exact TimeFin.
- intros q u a bd ls0 rt0 rr t R0 Call Entry E0 Fl _;exact(Protect w Later q u a bd ls0 rt0 R0 Call Entry rr t E0 Fl). }
pose proof(YJ _ _ Ce _ _ Hit)as C.
assert(A:YE caller ev).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)Hit));exact Even. }
destruct(YcN caller y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:body=Yh guestFn_emit_transfer_log)by(rewrite(Qch.entry_body caller _ _ _ _ _ C Enter);reflexivity).
subst body.
assert(M:mapped start)by exact(conj C0(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Reach.
destruct(Hp _ Init)as(hp&PtrH&Al&Cap).
destruct(Yigz input ctxt s0 k _ y ev(rec+n2w 16)%w rv hp D M Reach Fr A ltac:(lia)F PtrH Al Cap Body)as(top&Framed&Names).
exact(Heap _ _ hp top(path_mapped _ _ _ _ M Reach)Framed Names Init).
Qed.
End QV8.
Module QVs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QU Qaa Qao QaG QQ Qavv Qdj Qai QFg QJ Qyr Qps QaQ QG Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yih1 {F}(start h t:state 64 F)lower child msg rv bs tx fence first owns:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start YkN h ->lower<=clock h ->YH child ->YE h child ->Ya h(strlit "msg")msg ->YBb h ->evaluate(YkN,h)=(Some(panSem.Return rv),t) ->owns fence(w2n first-w2n fence) ->YZ h bs tx msg fence first owns ->Yaw h ->Yaw t.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat.
destruct(YeER start h t lower child msg rv Yy1 registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof Heat as(hp&old&fresh&warm&Ptr&Al&High&_&_&Low&MsgEnd&End&_).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yf1I h t bs tx msg fence first hp hp owns fence(w2n first-w2n fence)Heat Ptr Top(N.le_refl _) (N.le_refl _) (or_introl Region)_ _ Dom Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;apply Words.
+change(w2n hp<=scratchStart)in High;lia.
+intros ->;rewrite Yo in Off by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QVs.
Module Qcb9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaC QfR QbW Qat QZ QU QbS Qj2 QQ QjL QaI Qbt Qac QJ Qab QcXp QjV Q7p Qdi QaQ Qbs Qcu Qvc Qb3T QavJ.
Open Scope N_scope.
Theorem Yih2 {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->Ypy s msg ->Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaV s bs tx msg fence first owns ->Ygy s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,let more:=Yai owns packet stop in let Inv:=fun u=>YZ u bs tx msg fence first more/\ Ym1 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)in reached Ybe s Ycl en/\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\table_heap_frame s en packet stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en/\ (Inv mid ->Inv t/\(Yaw mid ->Yaw t) /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeDF s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(Y80 s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(Ygs mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr&Cat).
destruct(YemA post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell dir floor msg fence first more(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result)as(G&C&Words).
split;[exact(Ygs last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
split.
{ intros Links;apply(Ycb last t Final).
exact(YiaC post last packet(ValWord packet)bs tx msg fence first more(w2n stop-w2n packet) (or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Result(Ycb mid post Post Links)). }
intros a End;change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qcb9.
Module QcbA.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QxH QbW QjN QZ Qag QU QbS Qj2 QT2 QaX QaN QQ QjL Qd1 Qgm QoN Qbt Qxh QJ Qab Qdi QaQ QN Qae Qbs Qba Qvc Qad Qt2 QDE QZF Qb3T.
Open Scope N_scope.
Lemma Yih3:forall k,List.In k Yro ->YdLw k.
Proof.
assert(K:List.forallb(fun k=>List.forallb(Qag.entry_ok k YdLv)(functions guestAst))Yro=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in K;exact K.
Qed.
Local Opaque evaluate Yi.
Theorem Yih4 {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:mapped s ->Ya s(strlit "msg")msg ->Ypy s msg ->Yj s msg 24=Word ptr ->YaV s bs tx msg fence first owns ->Ygy s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists route last stop,reached Ybe s YdO route/\evaluate(YdO,route)=(Some(panSem.Return(ValWord packet)),last) /\ Yl t=Yl last/\Ya route(strlit "msg")msg/\Yj route msg 24=Word ptr/\ Ya route(strlit "out")packet/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ table_heap_frame s route packet stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\ (forall key,List.In key Yro ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\YZ route bs tx msg fence first(Yai owns packet stop) /\ Ym1 route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(Yg9 _ _ _ _(proj1 YrR)_ _ _ _ _(reached_root Ybe s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y60 _ _ _ _ _ Path)as Steps;change(follows_route Ypg YhF s YdO route)in Steps.
destruct(YRG s route YdO msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(YbQE(strlit "out")YdO ltac:(vm_compute;reflexivity)route last _ out Out E)).
injection Ret as<-.
destruct(Ykm _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YyV s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold Yn in H;rewrite Heap in H;now injection H).
subst hp.
destruct(YMB s route YdO packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yac packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YA6 key(Reflected key In)s route YdO packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbJ _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
split;[intros key H;exact(YA6 key(Yih3 key H)s route YdO packet fp sp C Arena Ordered Steps)|].
exact(Y80 s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End QcbA.
Module Q4x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QaC QfR QbW Qat QZ QU QbS Qj2 QQ QjL QaI Qbt Qac QJ QaW Qab QcXp Qcb9 QjV QjA Qdi Qa4 QY QaQ QG Qae Qbs Qcu Qvc QcbA QxH.
Open Scope N_scope.
Section Wrapper.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition Yih5(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Ycl en msg packet ->reached QG.entry_call start Ycl en ->evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->registered en ->registered mid ->Yaw en ->Yaw mid.
Definition Yih6(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YdO route msg packet ->reached QG.entry_call start YdO route ->evaluate(YdO,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->Yj entry msg 24=Word(n2w 0) ->(forall key,List.In key Yro ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybe entry YdO route ->registered route ->registered last/\(Yaw route ->Yaw last) /\forall a,watch a ->memory last a=memory route a.
Theorem Yih7(site:state 64 F)ls ret msg ptr packet tx log buf dir floor fence first(owns:word 64->N->Prop)(watch:word 64->Prop):let s:=set_locals ls(dec_clock site)in mapped start ->reached QG.entry_call start YcO site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->Ya s(strlit "msg")msg ->Ypy s msg ->Yj s msg 24=Word ptr -> (ptr=n2w 0 \/sourceBase<=w2n ptr) ->Yn s packet -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->Ygy s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) -> (forall a,watch a ->w2n a+8<=w2n packet) -> (sourceBase<=w2n ptr ->Yemr start lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first owns watch) -> (sourceBase<=w2n ptr ->Yih5 s msg tx log buf dir floor fence first owns watch) ->Yih6 s msg tx log buf dir floor fence first owns watch ->Yaw s ->Yaw ret/\ exists stop,YZ ret bs tx msg fence first(Yai owns packet stop) /\ Ym1 ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\ forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process PL Create Links.
assert(Visit:reached QG.entry_call start Ybe s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached Ybe s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(Yih4 s ret msg(n2w 0)packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)as(route&last&stop&To&End&Frame&Msg&Target&Out&Room&Span&Layout&Keys&GKeep&Init).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)End ltac:(lia)Msg Target Out Room Span Before Layout Keys Cell GKeep To Init)as(Last&Carry&Keep).
destruct(Ygs last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr&Scan).
split.
{ apply(Ycb last ret Frame).
apply Carry;exact(YiaB s route bs tx msg fence first packet stop owns Tables Layout Links). }
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(Yl ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(Yih2 s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Cover Ms Named Region Cell Low Tables Cat Run)as(en&mid&frame&stop&To&Body&Msg&Room&Span&Layout&Keys&Init&Finish).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)Body ltac:(lia)Msg Room Span Layout Keys Init)as(End&Keep).
destruct(Finish End)as((Returned&Scan) &Carry&Tail).
split.
{ apply Carry;exact(PL Low en mid frame packet stop(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)Body ltac:(lia)Msg Room Span Layout Keys Init End(YiaB s en bs tx msg fence first packet stop owns Tables Layout Links)). }
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.
End Wrapper.
End Q4x.
Module QCp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfR QbW QZ QlZ QU QbS Qj2 Qah QgI QQ Qfx QCY QRP Qac Qai QavX QJ Q4x Qyr QcF QjV QbKS Qfi QjA QbV Qfp QY QaQ QG Qek Qae Qbs QIu Qcu QGU.
Open Scope N_scope.
Definition Yih8 {F}(after:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:= (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG after msg) /\ w2n pl+64<=w2n msg/\w2n bo+72<=w2n msg/\(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) /\ YsE after msg bs/\YO2 after msg stop.
Definition Yih9 {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) :=forall after last frame packet stop,let owns:=Yai base packet stop in let registered:=fun s=>YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmR after frame ->Yj after frame 112=panSem.Word msg ->Ydq after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yih8 after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->registered last ->Yaw after ->Yaw last.
Theorem YihA input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall site ls msg tx log buf dir floor fence first base watch, (w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->Yfn7 site bs pl rows n bo arr tx log buf ws dir floor fence ->YNR site msg fence first ->YsE site msg bs ->Yih9 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base ->Yih5 start lower bo arr pl rows n bs ws(set_locals ls(dec_clock site))msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch ArrTx Seed Warm Recipient Tail en mid frame packet stop owns registered Origin Root Run Cut Name MsgEnd Span Prefix SavedKeys(Group&Catalog)Final Links.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&_&_&_&_&_&_&_&Fits).
destruct(Ycn _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YeDu input ctxt s0 k lower en mid frame msg hp D U' P' Root Name ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower YaA after msg packet).
{ destruct Origin as(originSite&originLs&ret&R&E&V&T&Local&Heap&To).
exists originSite,originLs,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(Yhp en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
assert(AfterLinks:Yaw after).
{ destruct Frame as[H T A S B G Dom Byte Keep].
refine(Yf1J en after bs tx msg fence first hp hp owns hp 0 Group H T(N.le_refl _)ltac:(lia) (or_intror eq_refl)B G Dom Byte _ Links).
intros x Bound _;exact(Keep x Bound). }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Prefix;constructor;assumption).
assert(Names2:forall key,List.In key[strlit "bal_accounts";Yaf false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key[<-|[<-|[]]];apply Keys;cbn;tauto. }
destruct(Yfn9 site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns Seed Warm SiteFrame Frame(fun key I=>SavedKeys key(or_intror(or_intror I)))Names2(proj1 After)PacketOwned)as(Scan&Pl&Bo).
pose proof(YenM site en msg bs packet stop Recipient SiteFrame MsgEnd)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold Yn in HpStop,Before;rewrite HpStop in Before;injection Before as<-.
pose proof(YenM en after msg bs stop stop InEn Frame ltac:(lia))as InAfter.
pose proof(YfnA site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(YfnB site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(YfnB en after msg stop stop EntryHead Frame)as AfterHead.
apply(Ycb last mid Exit).
refine(Tail after last frame packet stop OriginAfter(reached_trans _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link(Handles(Yfmo en bs tx msg fence first owns Group))MsgEnd Span After(conj Scan(conj Pl(conj Bo(conj ArrTx(conj InAfter AfterHead)))))_ AfterLinks).
exact(Ygs mid last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)Final).
Qed.
End QCp.
Module QQn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhb Qab Qcv QN Qar Qau Qae Qcy.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcC Qmq QeF QaQ.
Import ProtectedGlobal.
Import pan_commonProps.
Import list.
Import Qcar QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QxR Qqi Q5p QZp QaC Qat Qdi QbS Qbs.
Lemma allocation_active(s:S)bs tx msg fence first(small owns:word 64->N->Prop):YaV s bs tx msg fence first owns -> (forall b len,small b len ->owns b len) ->YaV s bs tx msg fence first small.
Proof.
intros(h&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds)Cover.
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros b len R;exact(Bounds b len(Cover b len R))]].
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R&Sep);split;[exact R|].
intros b len c k Own;exact(Sep b len c k(Cover b len Own)).
Qed.
  Theorem packet_cache_seed(start s en:S)bs pl rows n bo arr tx log buf msg fence first packet stop owns:YnO s bs pl rows n bo arr tx log buf msg fence first ->YdQ start s bs arr ->YaV s bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->process_cache_exit start en bs arr tx msg fence first packet/\ YnO en bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(world&item&Gaps&Place&Live&Journal&Group) (h&w&q&Hw&Work&W&_&Gap)Tables Cover Heap Span Key.
destruct Live as(hp&H&A&Cap&Low&Ready).
pose proof Ready as(Name& (_&Slot) &_&_&R).
destruct W as(Name0& (_&Slot0) &_&_&R0).
rewrite Name in Name0;injection Name0 as<-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(Ya8 s hp h item q(YaQ _ _ _ R)(YaQ _ _ _ R0)Addr).
subst q.
pose proof(Yibe s bs pl rows n bo arr tx log _ msg fence first _(allocation_active s bs tx msg fence first _ owns Tables Cover)Group)as Protected.
pose proof Heap as[Before After Align Bounds Bs Ts D B Keep].
unfold Yn in Before,H;rewrite Before in H;injection H as<-.
pose proof Tables as(top&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in Ptr;rewrite Before in Ptr;injection Ptr as<-.
destruct(placed_cache_frame s en packet stop packet bs world item Heap(N.le_refl _)Key Ready Place ltac:(lia))as(_&NewPlace).
assert(NewLive:Yaz en world item).
{ exists stop;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(YiR s en packet stop world item Ready(proj1 Bounds)Key D B _).
intros b len a Reg Cell;apply Keep;pose proof(YlB s packet world item Low Ready b len Reg);unfold YA in Cell;lia. }
set(base:=Ynh world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof(Ycy4 s en bs tx msg fence first packet stop base Protected Before After Align ltac:(lia)Bs Ts D B Keep)as More.
split.
- exists world,item,(Yai base packet stop),(w2n stop-w2n packet).
split;[exact(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))|].
split;[intros b len Seg;exact(proj2(proj2(Gaps b len Seg)))|].
refine(conj(or_intror(conj eq_refl eq_refl))(conj _(conj Work(conj NewPlace(conj NewLive(conj _(conj _(YAe en bs tx msg fence first _ More)))))))).
+lia.
+intros b len Seg;destruct(Gap b len Seg)as[L|[L _]];auto.
+intros b len Seg Late;split;[|exact(or_introl(or_intror(or_intror Seg)))].
left;exact(proj2(proj2(YlB s packet world item Low Ready b len(or_intror Seg)))).
- exists world,item;refine(conj Gaps(conj NewPlace(conj NewLive(conj Journal _)))).
apply YAe.
exact(allocation_active en bs tx msg fence first base _ More(fun b len Own=>or_introl Own)).
Qed.
Import QYh.
Lemma creation_cache_frame(x y:S)bs pl rows n bo arr tx log buf msg fence first:Yl y=Yl x ->YnO x bs pl rows n bo arr tx log buf msg fence first ->YnO y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Frame(world&item&Gaps&Place&Live&Journal&Group).
exists world,item;refine(conj Gaps(conj _(conj _(conj Journal(YhI x y bs tx msg fence first _ Frame Group))))).
- change(Ych(Yl y)world bs);rewrite Frame;exact Place.
- exact(YpV x y world item Live(f_equal(fun s=>(memory s,globals s))Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
Qed.
Lemma allocation_heap_frame(s x y:S)packet stop:table_heap_frame s x packet stop ->Yl y=Yl x ->table_heap_frame s y packet stop.
Proof.
intros H E;destruct H;constructor;try assumption.
all:match goal with|- ?Z=>let app:=eval pattern y in Z in lazymatch app with ?P _=>change(P(Yl y));rewrite E;assumption end end.
Qed.
End QQn.
Module QZ0.
Import QcZk QcZn Qtk.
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
Import QT Qag QfX Qhj Qcl Qaa QbL Qao QaG QbK QaU QQ QdD QJ Qab QmM QfL Qud Qpv QrL QN QbAl Qlw QzL.
Open Scope N_scope.
Import QlU Qkf Qau.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QJI Qa2 ProtectedGlobal.
Section Start.
Variable Step:S->Prop.
Hypothesis Yifq:forall x y,Yl y=Yl x ->Step x ->Step y.
Hypothesis YihB:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k(strlit "ws"::YrQ) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Step x ->Step y.
Lemma YihC(s t:S)ev rec ret:mapped s ->empty_word s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yah r ->Step z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YVb _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(Yifq z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yh5 handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yl st));rewrite Hst;change(Yil z(strlit "evm_empty")).
refine(YtF _ en z _ _ _ B);change(empty_word(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Yup st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YMp st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
apply(Yifq u before Res).
refine(YihB st u Mst D Byte _(fun a Bound=>Words a ltac:(lia)) (Yifq z st Hst(Keep en z _ Site Entry B eq_refl))).
intros k[<-|K].
+exact(YbP(strlit "ws")_(YbL(strlit "ws")5)Ynl ltac:(vm_compute;reflexivity)st u _(proj1 Mst)Hand).
+apply Keys;cbn in K|-*;tauto. }
destruct Pre as(R&Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YK6 _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yo in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(Yifq last t End).
refine(YihB before last _ D Byte _ Low Prev).
2:{ intros k _;now rewrite G. }
change(mapped(Yl before)).
destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- rewrite S0;exact(YI _ _ _ _ B Men).
- destruct(Yh5 handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
rewrite Res;apply(YI _ _ _ _ Hand).
change(mapped(Yl handler));rewrite S0;exact(YI _ _ _ _ B Men).
Qed.
End Start.
End QZ0.
Module QXz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab QN Qar Qau Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcC.
Import Qoh Qa2 QU ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcar QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qadb QFg Qdj QaG Qai Qao Qa2 ProtectedGlobal QU QG QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QxR Qavv QcHQ.
Local Definition handler_cache_keys:=map strlit["ws";"heap_ptr";"bs";"ts"].
Lemma handler_cache_keys_ok:forallb(fun k=>call_global_check k(preserves_key k 4)Yyr)handler_cache_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem matched_cache_return(start h t:S)lower child msg rv bs arr tx fence first packet:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start YkN h ->lower<=clock h ->YH child ->YE h child ->Ya h(strlit "msg")msg ->YBb h ->evaluate(YkN,h)=(Some(panSem.Return rv),t) ->process_cache_exit start h bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run(world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place& (hp&Ptr&A&Cap&Low&Ready) &Gap&Apart&Tables).
destruct(YeER start h t lower child msg rv handler_cache_keys handler_cache_keys_ok M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof Tables as(top&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory h a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite Yo in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(YrD h t world bs lo hi(Yq item)Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(YiR h t hp hp world item Ready(N.le_refl _) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Reg Cell;pose proof(YlB h hp world item Low Ready b len Reg)as Fit.
unfold YA in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite Yo in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold YU in MsgGap;lia.
+split;[exact Gap|split;[exact Apart|]].
refine(Yhov h t bs tx msg fence first owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)Tables Region Ptr Top A(conj(N.le_refl _)Cap)_ Dom Byte Keep).
intros k[-> | ->];apply Keys;cbn;tauto.
Qed.
End QXz.
Module QcbB.
Import QP3 Qxi QCY QPK QVr QHe QWz Qhl Qcb5 Qcb6 QaC Qat Qay QSA QXk QAL Qfx Qkk Qaw QbV Qaa QcK QUT QuA QBT Qcl Qak Qag Qaq QEl Qq9 Qfi QgI Qqz QJ Qcc QkV Qhk QTC Qvm QF2 Qwg Qcaz Qdw.
Import Qcf QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qcc Qa2 QU Qwi Qaw QbS Qbj QaG Qah QgI QQ QaI Qdj Qfx Qyl Qac Qai Qbn QkV QFg QhF QJI QUi Qee QJ QaW Qab Qaj QOH QcF QjV QNI Qq9 Qfi QjA QbV Qfp QY QRb QN QG Qae Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QaU QdD QXz Qao.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma child_cache_same(s t:S):owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->live_child_cache s ->live_child_cache t.
Proof.
intros Owned Room Ms Eq Dom Byte((Group&Cat) &Cold&Cache).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split.
- refine(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr ltac:(now rewrite Gl)Cold Cache).
Qed.
Lemma live_child_older:owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k(strlit "ws"::YrQ) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->live_child_cache x ->live_child_cache y.
Proof.
intros Owned Room x y M Dom Byte Keys Mem((Group&Cat) &Cold&Cache).
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame x y hp hp).
{ constructor;try assumption.
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)High).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Mem;change(w2n hp<=scratchStart)in High;lia. }
split.
- refine(Yhp x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M(conj Group Cat)Owned Room Fr _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr(Keys _(or_introl eq_refl))Cold Cache).
Qed.
Lemma fields_same(s t:S)frame:live_child_cache s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros(_& (world&item&_&_&_&_&Group) &_).
exact(Yigx s t bs tx msg fence first frame owns _ Group(or_introl(YkT _ _ _ _ _ _ _ _ _ _ _))).
Qed.
Definition prepared_cache_sites(post:S) (frame:word 64):= (forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live_child_cache head ->Done finish).
Lemma live_child_frame(x y:S):Yl y=Yl x ->live_child_cache x ->live_child_cache y.
Proof.
intros Frame(Reg&Cold&Cache).
exact(conj(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Reg) (conj(creation_cache_frame x y _ _ _ _ _ _ _ _ _ _ _ _ Frame Cold) (process_exit_frame start x y _ _ _ _ _ _ _ Frame Cache))).
Qed.
Theorem prepared_post_return(Post:S->Prop)input ctxt s0 k post last frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->YbV bs tx log bo arr floor ->wrapper_packet_origin start lower prepared post msg packet -> (forall z,reached prepared post(Yh guestFn_modify_state_commit)z ->YbC z log) ->reached QG.entry_call start prepared post ->lower<=clock last ->YE post frame ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->live_child_cache post ->transfer_fields post msg tx fence frame owns -> (forall x y,Yl y=Yl x ->Post x ->Post y) -> (forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live_child_cache head ->Post finish) ->Post last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev(Reg&Cold&Cache)Fields PostFrame DriveSite.
destruct(Ycn _ _ _ U P)as(U' &P').
assert(M:mapped start)by(rewrite Eq;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
pose proof(Yfmm input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)D)as Step.
rewrite<-Eq in Step.
destruct(Step U' P' Root Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&Link&Geometry&Quiet).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite(proj1 Cells))Cold Cache)as(CL&PL).
assert(Initial:live_child_cache en).
{ exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL) (process_exit_frame start launch en _ _ _ _ _ _ _ In PL))). }
pose proof(reached_trans _ _ _ _ _ _ Visit Entry)as AtStart.
pose proof(reached_trans _ _ _ _ _ _ Visit Head)as AtHead.
assert(Time:lower<=clock mid).
{ pose proof(YaP _ _ _ _ AtStart)as A;rewrite Ev,InitRun in A;cbn[snd]in A;lia. }
apply(PostFrame finish last Fend).
apply(DriveSite head finish out AtHead Drive T).
destruct(classic(Yko en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof(proj1 RegEn)as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YeDK en mid frame rec rv hp(strlit "ws"::YrQ)ltac:(vm_compute;reflexivity)ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp hp bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_introl eq_refl)) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
exact(conj(proj1(Quiet Silent))(conj(creation_cache_frame mid head _ _ _ _ _ _ _ _ _ _ _ _ Fh Cm) (process_exit_frame start mid head _ _ _ _ _ _ _ Fh Pm))).
- apply(live_child_frame mid head Fh).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
refine(YihC live_child_cache live_child_frame(live_child_older Owned Room)en mid frame rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
intros u z r Site Same Body Finished.
pose proof(YaP _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame en u Same Initial)as LiveU.
assert(ActiveU:YE u frame).
{ unfold YE;rewrite(f_equal(@globals 64 _)Same:globals u=globals en);exact EvEn. }
assert(Slot:Yj u frame 112=Yj post frame 112).
{ exact(eq_trans(f_equal(fun z=>Yj z frame 112)Same)Link). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns post launch u h frame(conj Reg(conj Cold Cache))HF(eq_trans Same In)Slot Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u frame lower(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
assert(O:wrapper_packet_origin start lower prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier(reached_trans _ _ _ _ _ _ AtStart Site)))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u lower D Eq U P(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root AtStart)Site)O(fun z0 R=>JournalAt z0(reached_trans _ _ _ _ _ _ AtStart(reached_trans _ _ _ _ _ _ Site R)))Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u frame lower D)as StepDispatch.
rewrite<-Eq in StepDispatch.
pose proof(StepDispatch(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root AtStart)Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
refine(Yigh live_child_cache u z r lower _(path_mapped _ _ _ _ Me Site)LiveU Body Finished ltac:(lia) (conj Move(conj Dispatch _))).
+intros x y Mx(Gl&Dom&Byte&Words).
refine(live_child_older Owned Room x y Mx Dom Byte _ Words).
intros;now rewrite Gl.
+assert(Tlaunch:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Visit)as A;rewrite Ev in A.
destruct(evaluate(Yce,launch))as[rr zz]eqn:E;cbn[snd]in A;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Evx:FLOOKUP(globals launch)(strlit "ev")=Some(ValWord frame))by(rewrite<-(f_equal(@globals 64 _)In:globals en=globals launch);exact EvEn).
assert(Curx:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-(f_equal(@globals 64 _)In:globals en=globals launch);exact Name).
pose proof(Yih0 input ctxt s0 k lower launch u r z frame rec live_child_cache D)as Emit.
rewrite<-Eq in Emit.
refine(Emit U P Seeds Tlaunch(reached_trans _ _ _ _ _ _ Root Visit)Evx Curx(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root AtStart)Site) (eq_trans Same In)Body Finished ltac:(lia)_ _).
*intros y((Group&_) &_).
destruct Group as(hp&os&fs&ws0&Ptr&Align&High&_);exists hp;auto.
*intros x y hp top Mx Framed Keys(Registered&ColdX&CacheX).
split.
-- refine(Yhp x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mx Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
-- exact(packet_cache_open start x y hp top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
Qed.
Theorem prepared_cache_return input ctxt s0 k post last frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->YbV bs tx log bo arr floor ->wrapper_packet_origin start lower prepared post msg packet -> (forall z,reached prepared post(Yh guestFn_modify_state_commit)z ->YbC z log) ->reached QG.entry_call start prepared post ->lower<=clock last ->YE post frame ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->live_child_cache post ->transfer_fields post msg tx fence frame owns ->prepared_cache_sites post frame ->Done last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields Sites.
exact(prepared_post_return(fun x=>Done x)input ctxt s0 k post last frame D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)Sites).
Qed.
Definition prepared_data(s:S)frame(raised:bool):=live_child_cache s/\(raised=false ->transfer_fields s msg tx fence frame owns).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Definition depth_cache_sites(after:S) (frame:word 64):= (forall depth,reached YaA after Ya0 depth ->Yx depth=Yx after -> ~(exists te,Yj depth msg 8=Word te/\Yj depth te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YN site(strlit "set_delegation")args ->reached Ya0 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YE call frame ->Data frame call ->Data frame y) /\ (forall depth en,reached YaA after Ya0 depth ->Yx depth=Yx after ->reached Ya0 depth YaL en ->YE en frame ->Data frame en ->YsE en msg bs/\ forall gate,reached YaL en YzX gate ->Data frame gate ->Yfnf gate frame msg).
Lemma depth_cache_return input ctxt s0 k(after depth finish:S)frame raised v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YE after frame ->mapped depth ->reached YaA after Ya0 depth ->Yx depth=Yx after ->evaluate(Ya0,depth)=(YdK raised v,finish) ->lower<=clock finish ->live_child_cache depth ->transfer_fields depth msg tx fence frame owns ->owns fence(w2n first-w2n fence) ->Scan depth -> (forall en,reached Ya0 depth YaL en ->YgA en(frame+n2w 112)%w) ->depth_cache_sites after frame ->prepared_data finish frame raised.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq Body Time L F Region Scan0 Order(Auth&Plain).
pose proof(proj1 Layout)as Rec.
assert(Ev:YE depth frame)by(unfold YE;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycm depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yd4 frame)by(apply Ylw;rewrite<-(proj2 M);apply(Ycm depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
assert(Flow:Yah(YdK raised v))by(destruct raised;reflexivity).
enough(End:Data frame finish).
{ destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns finish End)as(G&Fields);exact(conj G(fun _=>Fields)). }
refine(depth_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns depth finish _ M Ev Rec Cells(conj Scan0(conj(proj2 L)F))Region Body Flow Time _).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YE call frame).
{ unfold YE;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yaj _ _(proj1 active_writer_table)Ya0 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YEk in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(Yd1n depth x frame msg te site(proj1 M)Ev Dom(proj1(proj2 F))Env Zero Visit)as Bad.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaL,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbI Ya0 depth site x _ args YaL ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur Data0)as(Recipient&Warm).
refine(phased_dispatch_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut Warm _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbI Ya0 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_data_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbI YaL call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2 Data0))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last Qhl.Yti fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qhl.Yti Mc Cur Rec(proj1(proj2(proj2(proj2 Data0))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfnw u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
Definition child_cache_sites(after last:S) (frame:word 64):=depth_cache_sites after frame/\ (forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YE post frame ->live_child_cache post ->prepared_cache_sites post frame) /\ (forall handler done,reached YaA after YkN handler ->evaluate(YkN,handler)=(Some(panSem.Return(ValWord frame)),done) ->lower<=clock done ->Ya handler(strlit "msg")msg ->YE handler frame ->Yfmu after handler msg ->~YBb handler -> ~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) ->live_child_cache handler ->forall depth finish v,reached YaA after Ya0 depth ->Yx depth=Yx after ->mapped depth ->YE depth frame ->YH frame ->Yd4 frame ->Data frame depth ->evaluate(Ya0,depth)=(YdK true v,finish) ->lower<=clock finish ->Yl handler=Yl finish -> (forall en,reached Ya0 depth YaL en ->YgA en(frame+n2w 112)%w) ->Done done).
Theorem child_cache_return input ctxt s0 k(after last:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->YbV bs tx log bo arr floor ->wrapper_packet_origin start lower YaA after msg packet -> (forall z,reached YaA after(Yh guestFn_modify_state_commit)z ->YbC z log) ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->Yj after frame 112=Word msg ->mapped after ->Ya after(strlit "msg")msg ->YE after frame ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->live_child_cache after ->transfer_fields after msg tx fence frame owns ->owns fence(w2n first-w2n fence) ->Scan after ->Covered ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->child_cache_sites after last frame ->Done last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields Region ScanInit Cover Early AB BT(DepthSite&PreparedSites&HandlerSite).
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YE post frame ->live_child_cache post ->transfer_fields post msg tx fence frame owns ->Done last).
{ intros post To Ev Ac Live Inputs.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_cache_return input ctxt s0 k post last frame D Init U P Seeds Geo O(fun z R=>JournalAt z(reached_trans _ _ _ _ _ _ To R)) (reached_trans _ _ _ _ _ _ Root To)Cut Ac Owned Room Ev Live Inputs(PreparedSites post To Ev Ac Live)). }
destruct(Yfmv after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YE;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(child_cache_same after post Owned Room Ma Same(YbJ _ _ _ _ At) (Qbj.reached_byte_order _ _ _ _ At)Initial).
+exact(fields_same after post frame Initial Same(YbJ _ _ _ _ At) (Qbj.reached_byte_order _ _ _ _ At)Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached Ya0 depth YaL en ->YgA en(frame+n2w 112)%w).
{ intros en Hit.
destruct(Ycn _ _ _ U P)as(Up&Pp).
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
refine(YuR start after depth en lower frame _ M0 _ Up Pp(reached_trans _ _ _ _ _ _ Root Prep)_ Layout0 To Eq Hit _).
- rewrite Init;exact(Qaw.Yab _ _ _ D).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n frame+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(BA:w2n bs+80<=w2n arr+128)by(unfold YbV in Geo;lia).
pose proof(depth_cache_return input ctxt s0 k after depth finish frame raised v D Init Root Origin Cover Early(proj1(proj2(proj2(proj2 Geo))))U P BA(proj2(proj2(proj2(proj2 Geo))))AB BT Layout0 Active Md Depth Eq Body ltac:(lia) (child_cache_same after depth Owned Room Ma Eq Dom Byte Initial) (fields_same after depth frame Initial Eq Dom Byte Fields)Region(Yy2 after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)Dom Byte Region ScanInit)Order DepthSite)as(Gf&Ff).
assert(Live:YE finish frame).
{ unfold YE;rewrite(YbP _ _(@YnB _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
pose proof(YaP _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(process_exit_frame start done last bs arr tx msg fence first packet End).
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(L:YE handler frame)by(unfold YE;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame finish handler Same Gf)as Current.
destruct(classic(YBb handler))as[Yes|No].
*destruct(Ycn _ _ _ U P)as(Up&Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
refine(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet M _ Up Sp(reached_trans _ _ _ _ _ _ Root Entry)_ Rec L N Yes Handler(proj2(proj2 Current))).
-- rewrite Init;exact(Yab _ _ _ D).
-- pose proof(evaluate_clock _ _ _ _ Handler);lia.
*assert(Auth:~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
assert(Cells:Yd4 frame)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycm depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd7g depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _); [rewrite Gl;exact Active|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
refine(HandlerSite handler done Entry Handler ltac:(lia)N L SavedBank No Auth Current depth finish v Depth Eq Md _ Rec _ _ Body ltac:(lia)Same Order).
-- unfold YE;rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
-- apply Ylw;rewrite<-(proj2 Md);apply(Ycm depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity].
-- exact(conj(Yy2 after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)Dom Byte Region ScanInit) (conj(proj2(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial)) (fields_same after depth frame Initial Eq Dom Byte Fields))).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YE;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(child_cache_same finish post Owned Room(YI _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbJ _ _ _ _ At)|rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At)|exact Gf].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
refine(fields_same finish post frame Gf Same _ _(Ff eq_refl)).
-- rewrite Df,Dom;exact(YbJ _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End QcbB.
Module QcbC.
Import Qac.
Import panProps.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QaF QaU QQ Qbd Qb9 QJ Qab Q3b QcF QN Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qe5 QcK QcPc Qjw.
Import asm.
Import extra.
  Definition Y81(n:N):funname*list(exp 64):=match n with|49=>(strlit "op_balance",[]) |59=>(strlit "op_extcodesize",[]) |60=>(strlit "op_extcodecopy",[]) |63=>(strlit "op_extcodehash",[]) |71=>(strlit "op_selfbalance",[]) |84=>(strlit "op_sload",[]) |85=>(strlit "op_sstore",[]) |93=>(strlit "op_tstore",[]) |240=>(strlit "op_create",[]) |241=>(strlit "op_call",[]) |242=>(strlit "op_callcode",[]) |244=>(strlit "op_delegatecall",[]) |245=>(strlit "op_create2",[]) |250=>(strlit "op_staticcall",[]) |255=>(strlit "op_selfdestruct",[]) |_=>(strlit "op_log",[Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]])end.
Definition YihD(n:N):option(funname*list(exp 64)):=match Yf6(n2w n)dispatcher with|Some(_,Some(Seq(panLang.Call(Some(None,None))f args)(panLang.Return _)))=>Some(f,args) |_=>None end.
Example writer_routes:map YihD YfP=map(fun n=>Some(Y81 n))YfP.
Proof. vm_compute;reflexivity. Qed.
Lemma YihE n:List.In n YfP ->YihD n=Some(Y81 n).
Proof.
generalize writer_routes;generalize YfP as xs.
induction xs as[|a xs IH];[contradiction|].
cbn[map];intros Eq[<-|In];injection Eq as Head Tail;[exact Head|exact(IH Tail In)].
Qed.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let L:=fun s:state 64 F=> (YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s) /\Ycp s.
Definition YYA(s:state 64 F)(byte:word 8)lower:=let entry:=YaY s(w2w byte)in let '(f,args):=Y81(w2n byte)in forall ls rt r z,QJ.entry_call entry f args(Yoy f)ls rt ->let call:=set_locals ls(dec_clock entry)in reached Yz s(Yoy f)call ->evaluate(Yoy f,call)=(r,z) ->Yah r ->lower<=clock z ->L call ->L z.
Lemma handler_leaf s byte lower:mapped s ->List.In(w2n byte)YfP ->YYA s byte lower ->YiFv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s byte lower.
Proof.
intros M In Body;unfold YiFv;cbv zeta;set(entry:=YaY s(w2w byte));intros steps dest fn args ret Route At res z E Flow Cut Live.
pose proof(YihE _ In)as W.
unfold YihD in W;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in W.
rewrite Route in W;destruct dest as[[[d|][h|]]|];try discriminate W.
injection W as W;unfold YYA in Body;rewrite<-W in Body;fold entry in Body.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look in E;[|injection E as<- <-;contradiction].
destruct(clock entry=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call entry fn args b ls rt)by(exists vs;auto).
pose proof(YEJ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M At))Enter)as Name;subst b.
set(call:=set_locals ls(dec_clock entry)).
assert(Here:reached Yz s(Yoy fn)call)by(exact(YbI _ _ _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Enter)).
assert(Start:L call)by(exact(YiFw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns entry call eq_refl Live)).
fold call in E;destruct(evaluate(Yoy fn,call))as[[out|]u]eqn:B in E;[destruct out as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|injection E as<- <-].
eapply(YiFw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B I Cut Start)].
- injection E as<- <-.
eapply(YiFw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B Flow Cut Start)].
Qed.
End Driver.
End QcbC.
Module QcbD.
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
Import Qlt Qfk Qat Qab.
Open Scope N_scope.
Import Qqi QxR Qau.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcVW Qkf QfL QeY.
Lemma ordinary_pin_return(start a b:S)bs pl rows n bo arr tx log buf msg fence first packet:YiUL a b bs pl rows n bo arr tx log buf msg fence first ->Yfk a b bs tx msg fence first ->YnO a bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start a bs arr tx msg fence first packet ->YnO b bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start b bs arr tx msg fence first packet.
Proof.
intros(ws&kb&X&Bundle&Keep)Pass(world&item&Loc&_&Live&Journal&Group) (u&q&owns&bytes&Fence&Gap&Owned&Size&Work&_&L&Clear&Other&Tables).
destruct(YYB bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp&Pin).
pose proof(proj2(Y8U bs pl rows n bo arr tx log buf msg fence first ws kb X stamp a Pin))as At.
destruct(Y8U bs pl rows n bo arr tx log buf msg fence first ws kb X stamp b(Keep stamp Pin))as((_&next&addr&rows0& (Place&Prefix) &_) &New).
destruct(live_cache_unique a u q world item L Live)as(-> & ->).
destruct(live_cache_unique a ws(fst stamp)u q At L)as(-> & ->).
destruct(Pass _ Group)as(more&T&Incl).
split.
- exists ws,(fst stamp);exact(conj Loc(conj Place(conj New(conj Journal(Yet b bs tx msg fence first _ _ T Incl))))).
- destruct(Pass _ Tables)as(wide&R&Sub).
exists ws,(fst stamp),owns,bytes.
exact(conj Fence(conj Gap(conj Owned(conj Size(conj Work(conj Place(conj New(conj Clear(conj Other(Yet b bs tx msg fence first _ _ R Sub)))))))))).
Qed.
End QcbD.
