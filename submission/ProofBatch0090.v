From Candidate Require Import ProofBatch0053 ProofBatch0054 ProofBatch0043 ProofBatch0044 ProofBatch0004 ProofBatch0013 ProofBatch0009 ProofBatch0068 ProofBatch0067 ProofBatch0056 ProofBatch0037 ProofBatch0069 ProofBatch0066 ProofBatch0000 ProofBatch0005 ProofBatch0047 ProofBatch0014 ProofBatch0046 ProofBatch0042 ProofBatch0038 ProofBatch0012 ProofBatch0022 ProofBatch0030 ProofBatch0018 ProofBatch0026 ProofBatch0034 ProofBatch0024 ProofBatch0051 ProofBatch0023 ProofBatch0089 ProofBatch0006 ProofBatch0076 ProofBatch0015 ProofBatch0035 ProofBatch0052 ProofBatch0048 ProofBatch0001 ProofBatch0021 ProofBatch0055 ProofBatch0060 ProofBatch0028 ProofBatch0003 ProofBatch0040 ProofBatch0007 ProofBatch0074 ProofBatch0073 ProofBatch0070 ProofBatch0045 ProofBatch0057 ProofBatch0033 ProofBatch0039 ProofBatch0049 ProofBatch0036 ProofBatch0029 ProofBatch0050 ProofBatch0016 ProofBatch0063 ProofBatch0079 ProofBatch0011 ProofBatch0059 ProofBatch0072 ProofBatch0075 ProofBatch0064 ProofBatch0025 ProofBatch0061 ProofBatch0065 ProofBatch0058 ProofBatch0071 ProofBatch0019 ProofBatch0027 ProofBatch0062 ProofBatch0077 ProofBatch0041 ProofBatch0083 ProofBatch0084 ProofBatch0081 ProofBatch0082 ProofBatch0010 ProofBatch0031 ProofBatch0088 ProofBatch0008 ProofBatch0086 ProofBatch0087.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module Qz1f80.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Import Qz14b5.
Open Scope N_scope.
Import Qz1453 Qze85 Qz505.
Import Qz14bb Qz1522 Qz13fc.
Inductive withdrawal_layout_kind:Type:=
| PassiveLayout (suffix stop:word 64)
| ActiveLayout (payload rows count:word 64)(builder:builder_region)
| IndexedLayout (payload rows count buf:word 64).
Definition withdrawal_row_layout {F} layout (s:state 64 F)w bo arr:=
match layout with
| PassiveLayout suffix stop=>passive_withdrawal_state s w bo arr suffix stop
| ActiveLayout pl rows n builder=>active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder
| IndexedLayout pl rows n buf=>active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
active_builder_index s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf
end.
Lemma active_layout_same {F}(s t:state 64 F)pl rows n bo arr w builder:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
withdrawal_row_layout (ActiveLayout pl rows n builder)s w bo arr ->
withdrawal_row_layout (ActiveLayout pl rows n builder)t w bo arr.
Proof.
intros M G D B Gr;apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite M,G|exact D|exact B].
Qed.

Lemma indexed_layout_same {F}(s t:state 64 F)pl rows n bo arr w buf:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
withdrawal_row_layout (IndexedLayout pl rows n buf)s w bo arr ->
withdrawal_row_layout (IndexedLayout pl rows n buf)t w bo arr.
Proof.
intros M G D B (Group & Index);split;[exact(active_layout_same s t pl rows n bo arr w (BuilderKeyBuffer buf) M G D B Group)|].
pose proof Group as(hp & old & fresh & H & A & Hi & _).
apply(index_older_frame s t (w_bs w) pl rows n bo arr (w_ts w)(w_log w)(BuilderKeyBuffer buf) hp hp buf Group H);
try assumption;try lia;try now rewrite G;try solve[intros;now rewrite M].
all: try solve[unfold heap_ptr_at;rewrite G;exact H].
all: try solve[split;lia].
intros x _ _;exact(f_equal (fun m:word 64 -> _=>m x) M).
Qed.
End Qz1f80.

Module Qz1f81.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import Qzd97 Qz1e Qz15 Qzf Qzd Qz847 Qzd89 Qzd7b Qza0 Qzb Qza12 Qz848.
Theorem active_withdrawal_address_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder (block:bool) spec dest key value ret:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In spec(if block then block_rows++[account_index_table] else tx_rows) ->record_key_size spec=20 ->
gas_cell s (if block then bs else tx)(record_offset spec)=Word dest ->
96<=w2n key ->w2n key+20<=w2n bs ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros Group In Width Field Low High M Tab K V Run.
pose proof Group as(hp & old & fresh & _ & _ & _ & BsEnd & TxEnd & _).
refine(proj1(active_record_set s t bs pl rows n bo arr tx log builder block spec dest key value ret Group In Field M Tab K V
ltac:(rewrite Width;pose proof(w2n_lt bs);lia) _ Run)).
rewrite Width;exact(preblock_query_covered bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary withdrawal_three_address_set {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret:
withdrawal_tables s bo arr idx w ->
active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w) log builder ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t (w_bs w) pl rows n bo arr (w_ts w) log builder.
Proof.
intros(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & Block) & (_ & Read) & (_ & Write) & Rest) Group Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(active_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ true account_index_table _ key value ret Group
ltac:(apply in_or_app;right;left;reflexivity) eq_refl Block Lo ltac:(lia) M T K V Run).
- exact(active_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ false (Build_record_table 8 20 24 32) _ key value ret Group
ltac:(left;reflexivity) eq_refl Read Lo ltac:(lia) M T K V Run).
- exact(active_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ false (Build_record_table 16 20 24 32) _ key value ret Group
ltac:(right;left;reflexivity) eq_refl Write Lo ltac:(lia) M T K V Run).
Qed.
End Qz1f81.

Module Qz1f82.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f Qz822.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz12c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qz1453 Qz1f7e Qzdf8 Qzdf7 Qzc7.
Import Qzd7f Qz156b Qz1f81.
Theorem withdrawal_jset_active {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder:
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->active_block_transaction_tables t (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(active_withdrawal_journal_frame s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
pose proof(withdrawal_three_address_set en fin pl rows n bo arr idx w _ builder dest key val rv In Entry Dest Lo Bound (path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(active_block_transaction_tables(state_frame t)(w_bs w)pl rows n bo arr (w_ts w)(w_log w)builder);rewrite Frame;exact Out.
Qed.
Lemma withdraw_write_active_return {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder:
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
active_block_transaction_tables t (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:active_block_transaction_tables en (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder)by(exact Pass).
change(active_block_transaction_tables z (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder);destruct f;
first[exact(withdrawal_three_address_set en z pl rows n bo arr idx w _ builder _ addr val rv S PassEn D Lo End M eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_active en z bo arr idx w _ addr val rv pl rows n builder M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qz1f82.

Module Qz1f83.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import Qzd97 Qz1e Qz15 Qzf Qzd Qz847 Qzd89 Qzd7b Qza0 Qzb Qza12 Qz848.
Import Qz1525 Qz14bb.
Theorem indexed_withdrawal_address_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder (block:bool) spec dest key value ret buf:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_builder_index s bs pl rows n bo arr tx log builder buf ->
List.In spec(if block then block_rows++[account_index_table] else tx_rows) ->record_key_size spec=20 ->
gas_cell s (if block then bs else tx)(record_offset spec)=Word dest ->
96<=w2n key ->w2n key+20<=w2n bs ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_builder_index t bs pl rows n bo arr tx log builder buf.
Proof.
intros Group Index In Width Field Low High M Tab K V Run.
pose proof Group as(hp & old & fresh & _ & _ & _ & BsEnd & TxEnd & _).
refine(index_across_record_set s t bs pl rows n bo arr tx log builder block spec dest key value ret buf Group In Field M Tab K V
ltac:(rewrite Width;pose proof(w2n_lt bs);lia) _ Index Run).
rewrite Width;exact(preblock_query_covered bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary indexed_withdrawal_three_address_set {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret buf:
withdrawal_tables s bo arr idx w ->
active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w) log builder ->
active_builder_index s (w_bs w) pl rows n bo arr (w_ts w) log builder buf ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_builder_index t (w_bs w) pl rows n bo arr (w_ts w) log builder buf.
Proof.
intros(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & Block) & (_ & Read) & (_ & Write) & Rest) Group Index Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(indexed_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ true account_index_table _ key value ret buf Group Index
ltac:(apply in_or_app;right;left;reflexivity) eq_refl Block Lo ltac:(lia) M T K V Run).
- exact(indexed_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ false (Build_record_table 8 20 24 32) _ key value ret buf Group Index
ltac:(left;reflexivity) eq_refl Read Lo ltac:(lia) M T K V Run).
- exact(indexed_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ false (Build_record_table 16 20 24 32) _ key value ret buf Group Index
ltac:(right;left;reflexivity) eq_refl Write Lo ltac:(lia) M T K V Run).
Qed.
End Qz1f83.

Module Qz1f84.
Import Qzd77.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Qz14bb Qz145a Qza12 Qzc42 Qzc45 Qza0c Qz13fc Qz847.
Lemma journal_retains_account_index {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next buf:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->
heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
active_builder_index s bs pl rows n bo arr tx log builder buf ->active_builder_index t bs pl rows n bo arr tx log builder buf.
Proof.
intros bs tx log (h & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)
State H Ht Al Span Gl D B W Name Live;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof State as(hp0 & a & d & e & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Rest).
assert(SepB:=Sep log journal_bytes(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r & Index & Width & Order & Ready & Apart & Scratch).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Gr':instance_group t next owns(old++fresh)).
{ apply(group_older_frame s t hp next _ _ Gr (proj1 Span) D B);intros x Earlier Apart';apply(W x Earlier).
apply(Apart' log journal_bytes);left;unfold withdrawal_block_regions;right;right;right;left;right;auto. }
assert(Bo:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x [Lo E];apply W;[lia|destruct SepB;unfold bs in *;lia]]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x [Lo E];apply W;unfold tx,log in *;lia]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
intros h xs ys P B' T' G;unfold heap_ptr_at in P;rewrite Ht in P;injection P as <-.
destruct(record_groups_agree t next next bs tx _ _ old fresh xs ys _ _ Bo Tf Gr' B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L & Width' & Wide & Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(table_contents_frame s t hp next _ _ _ (table_lanes r) _ Content (proj1 Span) Width' eq_refl D B _).
intros b len x Seg Cell;pose proof(instance_span s hp r b len Ready Seg).
unfold contained_word in Cell;apply W;unfold log;lia.
Qed.
End Qz1f84.

Module Qz1f85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f Qz822.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz12c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qz1453 Qz1f7e Qzdf8 Qzdf7 Qzc7.
Import Qzd7f Qz156b Qz1f81.
Import Qz1f83 Qz1f84 Qz13fc Qz14bb.
Theorem withdrawal_jset_indexed {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder buf:
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder ->active_builder_index s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder buf ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->active_builder_index t (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder buf.
Proof.
intros M State Passive Index Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(active_withdrawal_journal_frame s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(journal_retains_account_index s en pl rows n bo arr idx w builder hp next buf Passive State H Hn Al Span Gl D B Write Name Index)as Indexed.
pose proof(indexed_withdrawal_three_address_set en fin pl rows n bo arr idx w _ builder dest key val rv buf In Entry Indexed Dest Lo Bound (path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(active_builder_index(state_frame t)(w_bs w)pl rows n bo arr (w_ts w)(w_log w)builder buf);rewrite Frame;exact Out.
Qed.
Lemma withdraw_write_indexed_return {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder buf:
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder ->active_builder_index s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder buf ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
active_builder_index t (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder buf.
Proof.
intros M W Pass Index Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:active_block_transaction_tables en (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder)by(exact Pass).
change(active_builder_index z (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder buf);destruct f;
first[exact(indexed_withdrawal_three_address_set en z pl rows n bo arr idx w _ builder _ addr val rv buf S PassEn Index D Lo End M eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_indexed en z bo arr idx w _ addr val rv pl rows n builder buf M S PassEn Index D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qz1f85.

Module Qz1f86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qz1453 Qz1f7f Qz1f7e.
Import Qz1f80.
Import Qz1f82 Qz156b Qzd7f.
Import Qz1f85 Qzd77.
Section PassiveCommit.
Variable layout : withdrawal_layout_kind.
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=
withdrawal_tables s bo arr idx w /\withdrawal_row_layout layout s w bo arr.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:state_frame t=state_frame s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof. intros E S;destruct layout;change(withdrawal_complete_tables_layout(state_frame t)bo arr idx w);rewrite E;exact S. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@data_stable F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B (St & Pass);split;[exact(withdrawal_tables_same bo arr idx w s t Mem G D B St)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf].
3:{ exact(indexed_layout_same s t pl rows n bo arr w buf Mem G D B Pass). }
2:{ exact(active_layout_same s t pl rows n bo arr w builder Mem G D B Pass). }
destruct St as(hp & a & d & e & H & Rest);assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
eapply(journal_passive_rows s t w bo arr idx suffix stop hp hp);[exists hp,a,d,e;exact(conj H Rest)|exact Pass|exact H|exact Ht|lia|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M (W & P) L H K V Run;split;[exact(withdraw_write_return s t bo arr idx w f key v addr val M W L H K V Run)|
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(withdraw_write_passive_return s t bo arr idx w f key v addr val suffix stop M W P L H K V Run)|exact(withdraw_write_active_return s t bo arr idx w f key v addr val pl rows n builder M W P L H K V Run)|split;[exact(withdraw_write_active_return s t bo arr idx w f key v addr val pl rows n (BuilderKeyBuffer buf) M W (proj1 P) L H K V Run)|exact(withdraw_write_indexed_return s t bo arr idx w f key v addr val pl rows n (BuilderKeyBuffer buf) buf M W (proj1 P)(proj2 P) L H K V Run)]]].
Qed.
Lemma set_account_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
apply(complete_tables_at_frame_layout u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact(write_complete_return_layout s u bo arr idx w TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_complete_layout {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exact(complete_tables_at_frame_layout fin t _ _ _ _ Exit(set_account_complete_layout en fin bo arr idx w addr val rv Me(complete_tables_at_frame_layout s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
Lemma withdraw_empty_complete_layout {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Run;pose proof(destroy_storage_empty_frame s t ret M(withdrawal_tables_empty _ _ _ _ _ (proj1 S))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(complete_tables_same_layout bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_complete_layout {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(complete_tables_at_frame_layout fin u _ _ _ _ Exit(withdraw_empty_complete_layout en fin bo arr idx w v Me(complete_tables_at_frame_layout s en _ _ _ _ Entry S)E))as U.
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
apply(complete_tables_at_frame_layout z t _ _ _ _(direct_return_frame _ _ _ _ End));exact(set_account_call_complete_layout u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (mapped_preserved _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_account_call_complete_layout s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_complete_tables_layout b bo arr idx w)by(exact(complete_tables_same_layout bo arr idx w u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
change(withdrawal_complete_tables_layout last bo arr idx w);apply(complete_tables_at_frame_layout z last _ _ _ _(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.

End PassiveCommit.

Definition withdrawal_complete_tables (suffix stop:word 64) {F:Type} := @withdrawal_complete_tables_layout (PassiveLayout suffix stop) F.
End Qz1f86.

Module Qz1f87.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Qz14bb Qz145a Qza12 Qzc42 Qzc45 Qza0c Qz13fc Qz847.
Import Qz1564 Qz18bc Qz1532 Qz1508 Qz14ff Qz1506 Qz14d4 Qz14eb Qz1531 Qz1e.
Import Parameters.

Theorem withdrawal_catalog_across_journal {F}(s t:state 64 F)pl rows n bo arr idx w hp next buf cell directory floor:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_tables s bo arr idx w ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->heap_ptr_at t next ->w2n hp<=w2n next<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
w2n log+journal_bytes<=floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M (h & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)
State (h0 & parts & records & zones & Dir & Snap & Live & Floor & Bound & Regions) H Ht Span D B W Name Accounts Limit.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj1 Dir)as Ph0;unfold heap_ptr_at in Ph0;rewrite H in Ph0;injection Ph0 as <-.
pose proof State as(hp0 & a & d & e & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Rest).
assert(SepB:=Sep log journal_bytes(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r & Index & Width & Order & Ready & Apart & Scratch & Protected).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Journal:owns log journal_bytes).
{ left;unfold withdrawal_block_regions;right;right;right;left;right;auto. }
assert(Bo:table_bindings_frame s t bs 80).
{ split;[exact D|intros x [Lo E];apply W;[lia|destruct SepB;unfold bs in *;lia]]. }
assert(Tf:table_bindings_frame s t tx 72).
{ split;[exact D|intros x [Lo E];apply W;unfold tx,log in *;lia]. }
assert(Keep:forall q b len a,List.In q(old++fresh) ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q base len x Member Seg Cell;destruct(proj1 Gr q Member)as(Q & Frame).
pose proof(instance_span s hp q base len Q Seg)as(_ & LimitQ).
pose proof(Frame log journal_bytes base len Journal Seg)as Out.
unfold contained_word in Cell;unfold segment_apart in Out;apply W;lia. }
destruct(table_groups_data_frame s t hp next bs pl rows n bo arr tx log builder old fresh Block Tx Gr
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) D B Bo Tf Keep)
as(Bt' & Tt' & After).
exists next,parts,records,zones;split.
- exact(catalog_directory_journal_frame s t hp next directory parts records zones floor log M Dir Floor Limit Ht (proj1 Span) D B Accounts W).
- split.
+ exists old,fresh;split;[exact Bt'|split;[exact Tt'|split;[exact After|]]].
destruct Snap as(xs & ys & X & Y & Old & Separated).
destruct(record_groups_agree s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X Y Old)as(<- & <-).
exact Separated.
+ split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n next)Regions))].
intros h xs ys Ptr B' T' G;unfold heap_ptr_at in Ptr,Ht;rewrite Ht in Ptr;injection Ptr as <-.
destruct(record_groups_agree t next next bs tx _ _ old fresh xs ys _ _ Bt' Tt' After B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Protected))]]]].
pose proof Ready as(L & Width' & Wide & Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(table_contents_frame s t hp next _ _ _ (table_lanes r) _ Content (proj1 Span) Width' eq_refl D B _).
intros base len x Seg Cell;pose proof(instance_span s hp r base len Ready Seg).
unfold contained_word in Cell;apply W;unfold log;lia.
Qed.
End Qz1f87.

Module Qz1f88.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd77.
Import Qzd89 Qzd8a Qzd71 Qzd6c Qzdee Qzd7f Qzd75 Qzd7b Qz84b Qz84d Qz89e Qz9b Qz1a0 Qz96 Qzd78 Qzd79 Qz819 Qz12c Qz1bd.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import Qzd97 Qz1e Qz15 Qzf Qzd Qz847 Qzd89 Qzd7b Qza0 Qzb Qza12 Qz848.
Import Qz1525 Qz14bb.
Import Qz1576 Qz1564 Qza01.
Theorem catalog_withdrawal_address_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) spec dest key value ret:
let builder:=BuilderKeyBuffer buf in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In spec(if block then block_rows++[account_index_table] else tx_rows) ->record_key_size spec=20 ->
gas_cell s (if block then bs else tx)(record_offset spec)=Word dest ->
96<=w2n key ->w2n key+20<=w2n bs ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder Group Catalog Cell Buf Code In Width Field Low High M Tab K V Run.
pose proof Group as(hp & old & fresh & _ & _ & _ & BsEnd & TxEnd & _).
refine(withdrawal_catalog_record_set s t bs pl rows n bo arr tx log buf cell directory floor block spec dest key value ret Group Catalog Cell Buf Code
In Field M Tab K V ltac:(rewrite Width;pose proof(w2n_lt bs);lia) _ Run).
intros h xs ys B Y Gr a Q;rewrite Width in Q.
destruct(preblock_query_covered bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia) a Q)
as(b & len & R & C);exists b,len;auto.
Qed.

Corollary catalog_withdrawal_three_address_set {F}(s t:state 64 F)pl rows n bo arr idx w buf cell directory floor dest key value ret:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
withdrawal_tables s bo arr idx w ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder (hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & Block) & (_ & Read) & (_ & Write) & Rest) Group Catalog Cell Buf Code Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(catalog_withdrawal_address_set s t bs pl rows n bo arr tx log buf cell directory floor true account_index_table _ key value ret Group Catalog Cell Buf Code
ltac:(apply in_or_app;right;left;reflexivity) eq_refl Block Lo ltac:(lia) M T K V Run).
- exact(catalog_withdrawal_address_set s t bs pl rows n bo arr tx log buf cell directory floor false (Build_record_table 8 20 24 32) _ key value ret Group Catalog Cell Buf Code
ltac:(left;reflexivity) eq_refl Read Lo ltac:(lia) M T K V Run).
- exact(catalog_withdrawal_address_set s t bs pl rows n bo arr tx log buf cell directory floor false (Build_record_table 16 20 24 32) _ key value ret Group Catalog Cell Buf Code
ltac:(right;left;reflexivity) eq_refl Write Lo ltac:(lia) M T K V Run).
Qed.
End Qz1f88.

Module Qz1f89.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f Qz822.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz12c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qz1453 Qz1f7e Qzdf8 Qzdf7 Qzc7.
Import Qzd7f Qz156b Qz1f81.
Import Qz1f83 Qz1f84 Qz13fc Qz14bb.
Import Qz1564 Qz1f87 Qz1f88 Qza01 Qzd77.
Theorem withdrawal_jset_catalog {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n buf cell directory floor:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->w2n log+journal_bytes<=floor ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M State Group Catalog Cell Buf Code Floor Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(active_withdrawal_journal_frame s en pl rows n bo arr idx w builder hp next Group State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(withdrawal_catalog_across_journal s en pl rows n bo arr idx w hp next buf cell directory floor
M Group State Catalog H Hn Span D B Write Name Accounts Floor)as Current.
apply(withdrawal_scan_catalog_frame fin t bs pl rows n bo arr tx log buf cell directory floor Frame).
exact(catalog_withdrawal_three_address_set en fin pl rows n bo arr idx w buf cell directory floor dest key val rv
In Entry Current Cell Buf Code Dest Lo Bound (path_mapped _ _ _ _ M Site)Te Ke Ve Call).
Qed.

Lemma withdraw_write_catalog_return {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n buf cell directory floor:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->w2n log+journal_bytes<=floor ->
sourceBase<=w2n addr ->w2n addr+27<=w2n bs ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M W Pass Catalog Cell Buf Code Floor Lo End K V Run.
pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(exact Pass).
assert(Cat:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor).
{ exact(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor eq_refl Catalog). }
apply(withdrawal_scan_catalog_frame z (set_locals (locals s) z) bs pl rows n bo arr tx log buf cell directory floor eq_refl).
destruct f;first[exact(catalog_withdrawal_three_address_set en z pl rows n bo arr idx w buf cell directory floor _ addr val rv
S PassEn Cat Cell Buf Code D Lo End M eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_catalog en z bo arr idx w _ addr val rv pl rows n buf cell directory floor
M S PassEn Cat Cell Buf Code Floor D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qz1f89.

Module Qz1f8a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qz1453 Qz1f7f Qz1f7e.
Import Qz1f80.
Import Qz1f82 Qz156b Qzd7f.
Import Qz1f85.
Import Qz1f89 Qz1f87 Qz1564 Qz1f86 Qza01 Qzd77.

Definition withdrawal_complete_catalog {F}(s:state 64 F)bo arr idx w pl rows n buf cell directory floor:=
withdrawal_complete_tables_layout (IndexedLayout pl rows n buf)s bo arr idx w /\
withdrawal_scan_catalog s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.

Section CatalogCommit.
Context (bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(block_key_address(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+journal_bytes<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=
withdrawal_complete_catalog s bo arr idx w pl rows n buf cell directory floor.

Lemma catalog_commit_at_frame {F}(s t:state 64 F):state_frame t=state_frame s ->catalog_complete s ->catalog_complete t.
Proof.
intros Frame (Tables & Catalog);split.
- exact(complete_tables_at_frame_layout (IndexedLayout pl rows n buf)s t bo arr idx w Frame Tables).
- exact(withdrawal_scan_catalog_frame s t (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor Frame Catalog).
Qed.

Lemma catalog_commit_same_data {F}(s t:state 64 F):
mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->catalog_complete s ->catalog_complete t.
Proof.
intros M Mem G D B (Tables & Catalog);split.
- exact(complete_tables_same_layout (IndexedLayout pl rows n buf)bo arr idx w s t Mem G D B Tables).
- pose proof(proj1 Tables)as(hp & a & d & e & H & _ & High & _).
refine(withdrawal_catalog_across_journal s t pl rows n bo arr idx w hp hp buf cell directory floor
M (proj1(proj2 Tables)) (proj1 Tables) Catalog H
ltac:(unfold heap_ptr_at;rewrite G;exact H) ltac:(lia) D B _ ltac:(now rewrite G) ltac:(now rewrite G) JournalFloor).
unfold journal_older_frame;intros x _ _;exact(f_equal(fun data=>data x)Mem).
Qed.

Lemma catalog_commit_write {F}(s t:state 64 F)f key v addr val:
mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
catalog_complete t.
Proof.
intros M (Tables & Catalog) Lo Hi K V Run;split.
- exact(write_complete_return_layout (IndexedLayout pl rows n buf)s t bo arr idx w f key v addr val M Tables Lo Hi K V Run).
- exact(withdraw_write_catalog_return s t bo arr idx w f key v addr val pl rows n buf cell directory floor
M (proj1 Tables)(proj1(proj2 Tables)) Catalog CellFit BufFit CodeFit JournalFloor Lo Hi K V Run).
Qed.

Lemma catalog_set_account {F}(s t:state 64 F) addr val ret:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
apply(catalog_commit_at_frame u t (direct_return_frame _ _ _ _ End));exact(catalog_commit_write s u TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val M W Lo Hi A V Call).
Qed.
Lemma catalog_set_account_call {F}(s t:state 64 F) addr val e1 e2:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exact(catalog_commit_at_frame fin t Exit(catalog_set_account en fin addr val rv Me(catalog_commit_at_frame s en Entry W)Lo Hi K Va E)).
Qed.
Lemma catalog_empty_storage {F}(s t:state 64 F) ret:mapped s ->catalog_complete s ->
evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Run;pose proof(destroy_storage_empty_frame s t ret M(withdrawal_tables_empty _ _ _ _ _ (proj1(proj1 S)))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(catalog_commit_same_data s t M Mem Gl D B S).
Qed.
Lemma catalog_destroy_account {F}(s t:state 64 F) addr ret:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A Run.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(catalog_commit_at_frame fin u Exit(catalog_empty_storage en fin v Me(catalog_commit_at_frame s en Entry S)E))as U.
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
apply(catalog_commit_at_frame z t (direct_return_frame _ _ _ _ End));exact(catalog_set_account_call u z addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (mapped_preserved _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem catalog_modify_state_commit {F}(s t:state 64 F) addr val ret:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(catalog_set_account_call s u addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:catalog_complete b)by(exact(catalog_commit_same_data u b Mu Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
eapply(catalog_commit_at_frame z);[exact(direct_return_frame _ _ _ _ End)|].
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(catalog_commit_at_frame fin z Exit(catalog_destroy_account en fin addr v0 Me(catalog_commit_at_frame b en Entry Up)Lo Hi Addr E)).
Qed.

End CatalogCommit.
End Qz1f8a.

Module Qz1f8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qzdfa Qzd0f Qz9cc Qza14 Qz1e3 Qz9aa.
Import Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qzd67.
Import SourceSemantics.
Import Qz9f8.
Import Qzafe Qz508.
Import Qz156c Qz14bb Qz1f84 Qz13fc.
Example empty_keeps_index: forallb(Qz257.entry_ok (builder_index_name false) empty_account_family)(functions guestAst)=true /\keeps_key (builder_index_name false) empty_account_family empty_sender_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz156b Qzd7f.
Theorem withdrawal_empty_indexed {F}(start s t:state 64 F)bo arr idx w pl rows n builder buf:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->active_builder_index s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->evaluate(empty_sender_call,s)=(None,t) ->active_builder_index t (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M Base Site St Group Index Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(journal_retains_account_index s t pl rows n bo arr idx w builder hp next buf Group St Hp Pt Align (conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,s)(proj1 Ms) Check _ _ Run).
- intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
- exact(run_keeps_key _ _ (proj1 empty_keeps_index) (empty_sender_call,s)(proj1 Ms)(proj2 empty_keeps_index) _ _ Run).
Qed.
End Qz1f8b.

Module Qz1f8c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qzdfa Qzd0f Qz9cc Qza14 Qz1e3 Qz9aa.
Import Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qzd67.
Import SourceSemantics.
Import Qz9f8.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qz257.entry_ok k ws_member)(functions guestAst)&&keeps_key k ws_member after_block_read)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz26.
Local Opaque guestAst guest_table.
Import Qz1453.
Theorem withdrawal_witness_passive input ctxt s0 k en last bo arr idx w nib lower rv suffix stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->passive_withdrawal_state en w bo arr suffix stop ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->passive_withdrawal_state last w bo arr suffix stop.
Proof.
intros D start At St (Slo & BaseLow & Room & Rows & h & aa & dd & ee & P0 & Top & Group) Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & Out & Bslot & Rd & Wr & Sto & Root & Sep & Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
unfold heap_ptr_at in P0;rewrite Hp in P0;injection P0 as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(FitTx:w2n(w_ts w)+72<dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Slo|split;[exact BaseLow|split;[exact Room|split]]].
- apply(passive_rows_frame en last w suffix stop Rows FitTx Dom);intros b n cell [(-> & ->)|(-> & ->)] [L Hx];apply Old;lia.
- exists next,aa,dd,ee;split;[exact H|split;[lia|]].
apply(group_data_frame en last hp next _ _ Group (proj1 Span) Dom Byte).
intros row b n x In Seg [Lo Hx];destruct(instance_span en hp row b n (proj1(proj1 Group row In))Seg)as(L & R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[table_address address_table]in L;lia.
Qed.
End Qz1f8c.

Module Qz1f8d.
Import Qz155a Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qzdfa Qzd0f Qz9cc Qza14 Qz1e3 Qz9aa.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qzd67.
Import SourceSemantics.
Import Qz9f8.
Import Qzdfb Qz1485 Qz2be Qz26.
Local Opaque guestAst guest_table.
Import Qz1f86 Qz1f8c.
Import Qz1f80.
Import Qze78.
Section Lift.
Variable layout : withdrawal_layout_kind.
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout layout) s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply((complete_tables_at_frame_layout layout) u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact((write_complete_return_layout layout) s u bo arr idx w BlockRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->(withdrawal_complete_tables_layout layout) s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout layout) en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout layout) last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof((write_complete_return_layout layout) s u bo arr idx w TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact((complete_tables_at_frame_layout layout) u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout layout) m z bo arr idx w TransactionRead keyexp one addr(n2w 1) Mm ((complete_tables_at_frame_layout layout) u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact((complete_tables_at_frame_layout layout) z t _ _ _ _(eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me ((complete_tables_at_frame_layout layout) z en _ _ _ _ Entry Zt) Lo Hi Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout layout) last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout layout) f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account_optional)s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Visit)as(bs & nib & B & Nib & Above).
pose proof (proj1 W) as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
split;[exact(withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower v D (reached_trans _ _ _ _ _ _ Out Visit)(proj1 W) Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n sponge_frontier<=w2n(w_bs w))by(destruct (proj1 W) as(h & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Floor & _);exact Floor).
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(withdrawal_witness_passive input ctxt s0 k en last bo arr idx w nib lower v suffix stop D (reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W) Order Nib Above U P End ltac:(lia))| |].
- apply(withdrawal_group_witness_return input ctxt s0 k en last lower (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder nib v D (reached_trans _ _ _ _ _ _ Out Visit) Nib Above U P (proj2 W));[exact Floor'|exact End|lia].
- split.
+ apply(withdrawal_group_witness_return input ctxt s0 k en last lower (w_bs w) pl rows n bo arr (w_ts w)(w_log w)(BuilderKeyBuffer buf) nib v D (reached_trans _ _ _ _ _ _ Out Visit) Nib Above U P (proj1(proj2 W)));[exact Floor'|exact End|lia].
+ apply(withdrawal_index_witness_return input ctxt s0 k en last lower (w_bs w) pl rows n bo arr (w_ts w)(w_log w)(BuilderKeyBuffer buf) nib v buf D (reached_trans _ _ _ _ _ _ Out Visit) Nib Above U P (proj1(proj2 W))(proj2(proj2 W)));[exact Floor'|exact End|lia].
Qed.
End Lift.
End Qz1f8d.

Module Qz1f8e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qzdfa Qzd0f Qz9cc Qza14 Qz1e3 Qz9aa.
Import Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qzd67.
Import SourceSemantics.
Import Qz9f8.
Import Qzafe Qz508.
Import Qz1453 Qz1f7e.
Theorem withdrawal_empty_passive {F}(start s t:state 64 F)bo arr idx w suffix stop:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->passive_withdrawal_state s w bo arr suffix stop ->evaluate(empty_sender_call,s)=(None,t) ->passive_withdrawal_state t w bo arr suffix stop.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(journal_passive_rows s t w bo arr idx suffix stop hp next St Pass Hp Pt Size Dom Byte).
intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
Qed.
End Qz1f8e.

Module Qz1f8f.
Import Qz1f8b Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qzdfa Qzd0f Qz9cc Qza14 Qz1e3 Qz9aa.
Import Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qzd67.
Import SourceSemantics.
Import Qz9f8.
Import Qzdfb Qz1485 Qz2be Qz26.
Local Opaque guestAst guest_table.
Import Qz1f8d Qz1487 Qzafe Qzc41.
Import Qz1f8e Qz1f86.
Import Qz1f80.
Import Qz156c.
Section Complete.
Variable layout : withdrawal_layout_kind.
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:(withdrawal_complete_tables_layout layout) z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout layout) input ctxt s0 k out en z bo arr idx w addr lower v D Out Here ((complete_tables_at_frame_layout layout) s en _ _ _ _ eq_refl W) Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout layout) z b _ _ _ _ eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply((complete_tables_at_frame_layout layout) mid t _ _ _ _(eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(withdrawal_empty_account start b mid bo arr idx w M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B) Call)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(withdrawal_empty_passive start b mid bo arr idx w suffix stop M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B) Call)|exact(withdrawal_empty_active start b mid bo arr idx w pl rows n builder M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B) Call)|split;[exact(withdrawal_empty_active start b mid bo arr idx w pl rows n (BuilderKeyBuffer buf) M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B)) Call)|exact(withdrawal_empty_indexed start b mid bo arr idx w pl rows n (BuilderKeyBuffer buf) buf M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B))(proj2(proj2 B)) Call)]].
Qed.
End Complete.
End Qz1f8f.

Module Qz1f90.
Import Qz1f84 Qzd77 Qz13fc.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz1f8f Qz1f86 Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Section Complete.
Variable layout : withdrawal_layout_kind.
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_complete_tables_layout layout s bo arr idx w ->heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp(w_log w) ->
(match layout with IndexedLayout _ _ _ _=>FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false)|_=>True end) ->
withdrawal_complete_tables_layout layout t bo arr idx w.
Proof.
intros (St & Pass) H N A Span Gl D B W Name;split;[exact(tables_across_journal_frame s t bo arr idx w hp next St H N A Span Gl D B W)|
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(journal_passive_rows s t w bo arr idx suffix stop hp next St Pass H N(proj1 Span) D B W)|exact(active_withdrawal_journal_frame s t pl rows n bo arr idx w builder hp next Pass St H N A Span Gl D B W)|split;[exact(active_withdrawal_journal_frame s t pl rows n bo arr idx w (BuilderKeyBuffer buf) hp next (proj1 Pass) St H N A Span Gl D B W)|exact(journal_retains_account_index s t pl rows n bo arr idx w (BuilderKeyBuffer buf) hp next buf (proj1 Pass) St H N A Span Gl D B W Name (proj2 Pass))]]].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out credit_body s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached output_init out after_account_lookup b)in Next.

assert(Zs:(withdrawal_complete_tables_layout layout) z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout) input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter ((complete_tables_at_frame_layout layout) s _ _ _ _ _ eq_refl Input) Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout layout) z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached output_init out after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached output_init out commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:fresh_allocation_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:(withdrawal_complete_tables_layout layout) mid bo arr idx w).
{ destruct Fm as(G & Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- destruct layout;try exact Logic.I;rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout layout) f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(direct_return_frame _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout layout) en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout layout) mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End Qz1f90.

Module Qz1f91.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.

Import panLang.
Import Ast.
Import Parameters.
Import Qzd Qzf Qz8b Qz96 Qzdf9.
Open Scope N_scope.
Definition withdrawal_row_address rows j:=(indexed_word rows(n2w j)44+n2w 16)%w.
Lemma withdrawal_row_in_input (rows bs:word 64) j count:
sourceBase<=w2n rows ->w2n rows+44*count<=w2n bs ->j<count ->
sourceBase<=w2n(withdrawal_row_address rows j) /\w2n(withdrawal_row_address rows j)+27<=w2n bs.
Proof.
intros Start Span Active;pose proof(w2n_lt bs)as Max.
assert(J:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Product:w2n(n2w j*n2w 44:word 64)%w=j*44)by(unfold word_mul;rewrite w2n_n2w,J;change(w2n(n2w 44:word 64))with 44;rewrite N.mod_small;lia).
unfold withdrawal_row_address,indexed_word;rewrite frame_slot_offset by(unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia).
unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia.
Qed.
Definition withdraw_credit_call:=withdraw_call(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")].
Definition withdrawal_iteration:=match function_body guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
End Qz1f91.

Module Qz1f92.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz1f8f Qz1f86 Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f90 Qz1f91 Qz1490 Qz8b Qz385 Qz22 Qz76 Qz1d1 Qz6a6 Qz5cd.
Import Qz1e3.
Local Lemma credit_call_clock {F} f args (s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Variable layout : withdrawal_layout_kind.
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached output_init out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
change((withdrawal_complete_tables_layout layout) z bo arr idx w);exact((output_withdrawal_credit_complete_layout layout) input ctxt s0 k out en z bo arr idx w addr lower v D Out Path((complete_tables_at_frame_layout layout) s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w:
(withdrawal_complete_tables_layout layout) s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof(proj1 S)as(hp & a & d & e & H & Al & Hi & _).
apply((complete_tables_across_journal_layout layout) s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold heap_ptr_at;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
- destruct layout;try exact Logic.I;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?entry_state)=_=>set(b:=entry_state)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out A2))).
destruct(normal_arithmetic_bind _ _ _ _ _ _ (strlit "u256_mul") _ _ (proj1 Mb) ltac:(vm_compute;reflexivity) A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(seq_done _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:has_word en(strlit "w")(indexed_word rows(n2w j)44)).
{ unfold has_word;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout) en bo arr idx w)by(exact((complete_tables_same_layout layout) bo arr idx w b en Mem G Dom Byte ((complete_tables_at_frame_layout layout) s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
apply((complete_tables_at_frame_layout layout) last _ _ _ _ _ Exit);exact((complete_tables_at_frame_layout layout) after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n lower D Out Here ((complete_tables_at_frame_layout layout) s _ _ _ _ _ eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH (clock mid)L mid eq_refl t (j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia) Run Time).
Qed.
End CompleteRows.







Definition withdrawal_loop_complete (suffix stop:word 64) := @withdrawal_loop_complete_layout (PassiveLayout suffix stop).
End Qz1f92.

Module Qz1f93.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qzdfa Qzd0f Qz9cc Qza14 Qz1e3 Qz9aa.
Import Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qzd67.
Import SourceSemantics.
Import Qz9f8.
Import Qzdfb Qz1484 Qz1485 Qz2be Qz26.
Local Opaque guestAst guest_table.
Import Qz1486 Qz1487 Qzafe Qzc41.
Import Qzdf1 Qza2d Qz19d Qz197 Qz8a Qz2c1 Qz1b8 Qzfe Qz13b Qz822.

Import Qz2c1 Qz19d Qz9b.
Import Qz10b6 Qza27 Qzc41 Qza0 Qz505 Qzdf2 Qzd6a Qz1488 Qz148b Qzb0 Qz1d0 Qz351 Qzd39.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz148c Qz148d Qz148e Qz9d.
Import Qz9c9 Qz148f Qz8b Qz6a6 Qzc4 Qz1d1.
Import alist.
Import Qz1490 Qz1491 Qz385 Qz22 Qz76.
Import Qz1492 Qz5cd.
Import Qzaff.
Import Qz14a2.
Theorem withdrawal_loop_earlier_word input ctxt s0 k out bo arr idx w rows n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->w2n nib+64<=w2n cell ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
withdrawal_tables s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Before Journal Below.
exact(withdrawal_loop_earlier_word_observed input ctxt s0 k out bo arr idx w rows n lower cell nib D Out Order Lo Size Cap U P Front (or_introl(conj Before Journal)) Below).
Qed.
End Qz1f93.

Module Qz1f94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd88 Qza07 Qzd71 Qzd6c Qzd69 Qzd08 Qz848 Qz89e Qz9ca Qzc42 Qz849 Qza04 Qz1bd Qz12c Qza0c Qza12 Qza0f Qzd81 Qz1450 Qz9b Qz3c6 Qz45e.
Open Scope N_scope.
Import Qz1451 Qzd89 Qz9ab Qz15 Qz1e Qzf Qz1d0 Qz7ca Qzd15 Qzd87 Qz1a0 Qz30c Qzd14 Qz84f.
Import Qz1453 Qz1452 Qz9af Qzd6e Qz257 Qzd8a ProtectedGlobal Qzb Qz1dd.
Theorem fresh_passive_withdrawal_state {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start Qz9ab.fresh_tx_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock s ->
evaluate(Qz9ab.fresh_tx_call,s)=(None,t) ->journal_output_state s bo arr idx ->
exists w suffix stop,withdrawal_tables t bo arr idx w /\passive_withdrawal_state t w bo arr suffix stop.
Proof.
intros M B At U P Cut Run S;destruct(fresh_withdrawal_tables start s t lower bo arr idx M B At U P Cut Run S)as(w & State).
destruct(initialized_withdrawal_suffix start s t lower bo arr idx M B At U P Cut Run S)
as(stop & buf & log & bs & bt & ts & Sk0 & J0 & Bs & Bt & Ts & Hp & rd & wr & storage & a & d & e & Rd & Wr & St & Lr & Lw & Ls & End & suffix & Low & High & Rows & Group).
exists w,suffix,stop;split;[exact State|].
destruct State as(old & aa & dd & ee & H & Al & Fit & Sk & J & Cap & Bs' & Ts' & _ & _ & _ & _ & _ & Floor & Gap & Gap2 & _ & _ & _ & _ & _ & Bt' & Rd' & Wr' & St' & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Skeep:FLOOKUP(globals t)sk_key=FLOOKUP(globals s)sk_key).
{ pose proof initialized_tail_checked as(_ & _ & _ & _ & _ & Closed & _).
exact(run_keeps_key _ _ Closed (_,s) C (eq_refl:keeps_key sk_key after_init_name Qz9ab.fresh_tx_call=true) _ _ Run). }
destruct journal_globals_fixed as[(_ & Fixed) _].
pose proof(run_keeps_key _ _ Fixed (_,s) C (eq_refl:keeps_key(strlit "journal")after_init_name Qz9ab.fresh_tx_call=true) _ _ Run)as Jkeep.
change(FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))in Jkeep.
rewrite Skeep,Sk0 in Sk;injection Sk as EQ;subst buf;rewrite Jkeep,J0 in J;injection J as EQ;subst log.
rewrite Bs' in Bs;injection Bs as EQ;subst bs;rewrite Ts' in Ts;injection Ts as EQ;subst ts.
destruct Bt as(_ & BT);rewrite(proj2 Bt')in BT;injection BT as EQ;subst bt.
destruct Rd as(_ & RD);rewrite(proj2 Rd')in RD;injection RD as EQ;subst rd.
destruct Wr as(_ & WR);rewrite(proj2 Wr')in WR;injection WR as EQ;subst wr.
destruct St as(_ & ST);rewrite(proj2 St')in ST;injection ST as EQ;subst storage.
change(w2n sponge_frontier)with 2701132496 in Floor.
split;[lia|split;[lia|split;[lia|split;[exact Rows|exists stop,a,d,e;split;[exact Hp|split;[lia|exact Group]]]]]].
Qed.
End Qz1f94.

Module Qz1f95.
Import Qz155a Qzd77 Qzd7f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qzdfa Qzd0f Qz9cc Qza14 Qz1e3 Qz9aa.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qzd67.
Import SourceSemantics.
Import Qz9f8.
Import Qzdfb Qz1485 Qz2be Qz26.
Local Opaque guestAst guest_table.
Import Qz1f86 Qz1f8c.
Import Qz1f80.
Import Qze78.

Import Qz1f8a Qz1559 Qz155b Qz14ff Qz14fd Qz1564 Qz14d4 Qzd77 Qz1534 Qza01.
Section CatalogReads.
Context (bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(block_key_address(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+journal_bytes<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=
withdrawal_complete_catalog s bo arr idx w pl rows n buf cell directory floor.
Local Abbreviation AtFrame := (catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor).
Local Abbreviation Write := (catalog_commit_write bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor).

Lemma catalog_record_account_read {F}(s t:state 64 F) addr rv:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Run;destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply(AtFrame u t (direct_return_frame _ _ _ _ End));exact(Write s u BlockRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl SetIt).
Qed.
Theorem catalog_optional_account {F}(s t:state 64 F) addr rv:
mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->catalog_complete en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_complete last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(Write s u TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(Write m z TransactionRead keyexp one addr(n2w 1) Mm (AtFrame u m Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(AtFrame z t (eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(catalog_record_account_read en f addr r Me (AtFrame z en Entry Zt) Lo Hi Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t (eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.

Theorem output_withdrawal_optional_catalog input ctxt s0 k out s t addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out opt s ->
catalog_complete s ->w2n(w_bs w)<=w2n bo -> w2n(w_bs w)<=floor ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site St Order CatalogFloor Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(catalog_optional_account s t addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Lo Hi A);[|exact Run].
intros en last v Here (Tables & Catalog) End Ct;pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(bs & nib & B & Nib & Above).
pose proof(proj1 Tables)as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
assert(Front:w2n sponge_frontier<=w2n(w_bs w)).
{ destruct(proj1 Tables)as(h & aa & dd & ee & H0 & A0 & Max & K0 & J0 & Cap0 & B0 & T0 &
Low & KeyEnd & LogEnd & OutEnd & TxEnd & StartFloor & _);exact StartFloor. }
assert(Group:active_block_transaction_tables en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf))by(exact(proj1(proj2 Tables))).
assert(Ct':lower<=clock last)by(lia).
split.
- split.
+ exact(withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower v D Visit (proj1 Tables) Order Nib Above U P End Ct').
+ split.
* exact(withdrawal_group_witness_return input ctxt s0 k en last lower (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v D Visit Nib Above U P Group Front End Ct').
* exact(withdrawal_index_witness_return input ctxt s0 k en last lower (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v buf D Visit Nib Above U P Group (proj2(proj2 Tables)) Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,directory_read_piece en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower h0 directory parts records zones (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(catalog_index_witness_return input ctxt s0 k en last lower (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End CatalogReads.
End Qz1f95.

Module Qz1f96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qzdfa Qzd0f Qz9cc Qza14 Qz1e3 Qz9aa.
Import Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qzd67.
Import SourceSemantics.
Import Qz9f8.
Import Qzafe Qz508 Qz1487.
Import Qz156c Qz14bb Qz1f84 Qz13fc.
Example empty_keeps_index: forallb(Qz257.entry_ok (builder_index_name false) empty_account_family)(functions guestAst)=true /\keeps_key (builder_index_name false) empty_account_family empty_sender_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz156b Qzd7f.

Import Qz1f87 Qz1564 Qzd77 Qz1f95 Qz1f8a Qz1f8b Qza01 Qz2be Qz26 Qzc41.
Example empty_keeps_catalog:
forallb(Qz257.entry_ok (strlit "bal_accounts") empty_account_family)(functions guestAst)=true /\
keeps_key (strlit "bal_accounts") empty_account_family empty_sender_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem withdrawal_empty_catalog {F}(start s t:state 64 F)bo arr idx w pl rows n buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->withdrawal_scan_catalog s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n(w_log w)+journal_bytes<=floor ->evaluate(empty_sender_call,s)=(None,t) ->
withdrawal_scan_catalog t (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.
Proof.
intros builder M Base Site St Group Catalog FloorBound Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(withdrawal_catalog_across_journal s t pl rows n bo arr idx w hp next buf cell directory floor
Ms Group St Catalog Hp Pt (conj Size Bound) Dom Byte _ _ _ FloorBound).
- intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
- exact(run_keeps_key _ _ (proj1 empty_keeps_index) (empty_sender_call,s)(proj1 Ms)(proj2 empty_keeps_index) _ _ Run).
- exact(run_keeps_key _ _ (proj1 empty_keeps_catalog) (empty_sender_call,s)(proj1 Ms)(proj2 empty_keeps_catalog) _ _ Run).
Qed.

Theorem output_withdrawal_account_catalog input ctxt s0 k out s t bo arr idx w addr lower rv
pl rows n buf cell directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
withdrawal_complete_catalog s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->
w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(block_key_address(w_bs w))+52<=w2n(w_ts w) ->w2n(w_log w)+journal_bytes<=floor ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_complete_catalog t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site W Order Floor CellFit BufFit CodeFit JournalFloor Lo Hi A U P Run Time.
pose proof (evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D) as C.
pose proof (declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D) as Dom.
assert(M:mapped start).
{ unfold mapped;split;[exact C|exact Dom]. }
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:withdrawal_complete_catalog z bo arr idx w pl rows n buf cell directory floor).
{ apply(output_withdrawal_optional_catalog bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor
input ctxt s0 k out en z addr lower v D Out Here (catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor s en eq_refl W)
Order Floor Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply(catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor mid t (eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as FromStart.
split.
- split;[exact(withdrawal_empty_account start b mid bo arr idx w M (declaration_base _ _ _ D) FromStart (proj1(proj1 B)) Call)|].
split.
+ exact(withdrawal_empty_active start b mid bo arr idx w pl rows n (BuilderKeyBuffer buf) M (declaration_base _ _ _ D)
FromStart (proj1(proj1 B))(proj1(proj2(proj1 B))) Call).
+ exact(withdrawal_empty_indexed start b mid bo arr idx w pl rows n (BuilderKeyBuffer buf) buf M (declaration_base _ _ _ D)
FromStart (proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2(proj2(proj1 B))) Call).
- exact(withdrawal_empty_catalog start b mid bo arr idx w pl rows n buf cell directory floor M (declaration_base _ _ _ D) FromStart
(proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2 B)JournalFloor Call).
Qed.
End Qz1f96.

Module Qz1f97.
Import Qz1f84 Qzd77 Qz13fc.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz1f8f Qz1f86 Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f8a Qz1f96 Qz1f87 Qza01 Qzd6c Qz1f90.
Theorem output_withdrawal_credit_catalog input ctxt s0 k out s t bo arr idx w addr lower rv pl rows n buf cell directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_complete_catalog s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->
w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(block_key_address(w_bs w))+52<=w2n(w_ts w) ->
w2n(w_log w)+journal_bytes<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_complete_catalog t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site Input Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey Akey U P Run Cut.
set(Complete:=fun x:state 64 HostMemory.HostMemory=>withdrawal_complete_catalog x bo arr idx w pl rows n buf cell directory floor)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached output_init out after_account_lookup b)in Next.

lazymatch type of Look with evaluate(_,?st0)=_=>set(account_entry:=st0)in * end.
assert(Zs:Complete z).
{ apply(output_withdrawal_account_catalog input ctxt s0 k out account_entry z bo arr idx w addr lower ret pl rows n buf cell directory floor D Out Enter
(catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor s account_entry eq_refl Input)
Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor z b eq_refl Zs)as State.
pose proof(proj1(proj1 State))as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached output_init out after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached output_init out commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:fresh_allocation_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:Complete mid).
{ destruct Fm as(G & Old).
assert(Ptr:heap_ptr_at mid(heap_next hp(n2w 56)))by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Align:aligned 3(heap_next hp(n2w 56)))by(unfold heap_next;apply aligned_align).
assert(Span:w2n hp<=w2n(heap_next hp(n2w 56))<=w2n heap_limit)by(lia).
assert(Gl:withdrawal_global_frame b mid).
{ intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity]. }
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Framed:journal_older_frame b mid hp(w_log w))by(intros x Before _;exact(Old x Before)).
assert(Key:FLOOKUP(globals mid)(builder_index_name false)=FLOOKUP(globals b)(builder_index_name false))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals mid)(strlit "bal_accounts")=FLOOKUP(globals b)(strlit "bal_accounts"))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
split.
- exact(complete_tables_across_journal_layout (IndexedLayout pl rows n buf) b mid bo arr idx w hp(heap_next hp(n2w 56))
(proj1 State) H Ptr Align Span Gl Dom Byte Framed Key).
- exact(withdrawal_catalog_across_journal b mid pl rows n bo arr idx w hp(heap_next hp(n2w 56))
buf cell directory floor Mb (proj1(proj2(proj1 State))) (proj1(proj1 State))(proj2 State)H Ptr Span Dom Byte Framed Key Accounts JournalFloor). }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(after_commit & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid after_commit (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
exact(catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor f t
(eq_trans End(eq_trans Finish(eq_trans(direct_return_frame _ _ _ _ R)Exit)))
(catalog_modify_state_commit bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor
en f addr hp v Me (catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor mid en Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Qz1f97.

Module Qz1f98.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz1f8f Qz1f86 Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f90 Qz1f91 Qz1490 Qz8b Qz385 Qz22 Qz76 Qz1d1 Qz6a6 Qz5cd.
Import Qz1e3 Qzd6c.
Local Lemma credit_call_clock {F} f args (s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.

Import Qz1f8a Qz1f97 Qz1f87 Qz1564 Qz1f92 Qza01 Qzd77 Qz13fc.
Section CatalogCreditRows.
Context (bo arr idx:word64)(w:withdrawal_addresses)(pl input_rows row_count buf cell directory:word64)(floor:N).
Hypothesis BlockFloor:w2n(w_bs w)<=floor.
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(block_key_address(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+journal_bytes<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=
withdrawal_complete_catalog s bo arr idx w pl input_rows row_count buf cell directory floor.
Local Abbreviation AtFrame := (catalog_commit_at_frame bo arr idx w pl input_rows row_count buf cell directory floor).
Theorem actual_catalog_row_credit input ctxt s0 k out s t rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached output_init out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
apply(AtFrame z (set_locals (locals s) z) eq_refl).
exact(output_withdrawal_credit_catalog input ctxt s0 k out en z bo arr idx w addr lower v pl input_rows row_count buf cell directory floor
D Out Path (AtFrame s en eq_refl State) Order BlockFloor CellFit BufFit CodeFit JournalFloor Begin End eq_refl U P Body Time).
Qed.

Lemma withdraw_reset_catalog {F}(s t:state 64 F):
mapped s ->catalog_complete s ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->catalog_complete t.
Proof.
intros M (Tables & Catalog) Run;split.
- exact(withdraw_reset_complete_layout (IndexedLayout pl input_rows row_count buf)s t bo arr idx w Tables Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof(proj1 Tables)as(hp & a & d & e & H & Al & Hi & _).
refine(withdrawal_catalog_across_journal s (set_global(strlit "journal_n")(ValWord(n2w 0))s) pl input_rows row_count bo arr idx w hp hp buf cell directory floor
M (proj1(proj2 Tables))(proj1 Tables) Catalog H _ ltac:(lia) eq_refl eq_refl _ _ _ JournalFloor).
+ unfold heap_ptr_at;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
+ intros x Old Outside;reflexivity.
+ cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
+ cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem withdrawal_iteration_catalog input ctxt s0 k out s t rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?entry_state)=_=>set(b:=entry_state)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out A2))).
destruct(normal_arithmetic_bind _ _ _ _ _ _ (strlit "u256_mul") _ _ (proj1 Mb) ltac:(vm_compute;reflexivity) A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(seq_done _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:has_word en(strlit "w")(indexed_word rows(n2w j)44)).
{ unfold has_word;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:catalog_complete en)by(exact(catalog_commit_same_data bo arr idx w pl input_rows row_count buf cell directory floor CellFit BufFit CodeFit JournalFloor
b en Mb Mem G Dom Byte (AtFrame s b eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_catalog_row_credit input ctxt s0 k out en mid rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(mapped_preserved _ _ _ _ Credit (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out At)))as Mm.
pose proof(withdraw_reset_catalog mid after Mm Mid Clear)as Cl.
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
eapply AtFrame;[exact Exit|exact(AtFrame after last F Cl)].
Qed.
Theorem withdrawal_loop_catalog input ctxt s0 k out rows n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
catalog_complete s ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_catalog input ctxt s0 k out (dec_clock s) mid rows j n lower D Out Here (AtFrame s (dec_clock s) eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH (clock mid)L mid eq_refl t (j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia) Run Time).
Qed.

End CatalogCreditRows.
End Qz1f98.

Module Qz1f99.
Import Qz197.
Import Qza01.
Import Qz7ca Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb Qz84f.
Import Parameters.
Import Qz9af Qz9b0 Qz15 Qzc7 Qz1e Qz11.
Import Qz1e3 Qz342 Qz9c9.
Import SourceSemantics.
Import Qz2ef Qz26.
Import lemmas.
Import Qz45f Qz12c.
Import Qz2c1.
Import Qzd02.
Import alignment.
Import Qza27.
Import extra.
Import option.
Import Qz150d Qzd77.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qz9ab.
Import Qzd14.
Import Qz17ec.
Import Qzd6e.
Import Qz14bb.
Import Qzd37.
Import Qz1532.
Import Qzd89.
Import Qzdf9.
Import Qz5cd.

Import Qz1492.
Import Qz1493.
Import Qz14a4.
Import Qz1f94.

Import Qz157a.
Import Qz10d5 Qz1750.
Import Qz15ae Qz15ad Qz1f8a Qz1f98.
Import Qz1710 Qz9b0 Qz9af Qz151a Qz13fa.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).

(* Framing back: the withdrawal loop/merge invariant gives prior_withdrawal_catalog, given the sk key address,
   the payload words and the key-buffer placement. *)



Example withdrawal_key_checks:before_cut tail_marker system_packet_site safe_before_init withdrawal_stmt=false /\
keeps_key sk_key after_init_name withdrawal_stmt=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* A reached, normally completing process_withdrawals call keeps prior_withdrawal_catalog, given the payload
   words at the merge and preservation of the loop invariant across incorporate_tx_into_block. *)



(* The WD premise of FirstRequestWalk, in its exact shape, from per-call payload/merge obligations and the pl local. *)
End Qz1f99.

Module Qz1f9a.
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
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz15d5 Qz1454 Qz144e Qz144c.
Import Qz15df Qz15dd Qz1564 Qz1509 Qz14eb Qz14d4 Qz1508 Qz1532 Qzd77 Qz2c1.
Theorem catalog_direct_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached Qz15.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(union_field_call off,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\memory t cell=memory s cell.
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(matched_withdrawal_rows off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)
as(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
destruct(indexed_catalog_group_union initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val
directory parts records zones M (reached_child _ _ _ _ _ _ At Edge) Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)
as(top & more & Grow & Growth & Final & New & Snap' & Ix' & Words).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;apply(Words (n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Lemma catalog_union_preserves_empty_outer {F}(initial s t:state 64 F)
bs pl rows n bo arr tx log builder (cell:word 64) off:
mapped initial ->reached Qz15.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(union_field_call off,s)=(None,t) ->
withdrawal_empty_outer s ->withdrawal_empty_outer t.
Proof.
intros M At In G Front Prior Run (ts & storage & Ts & Slot & Zero).
pose proof G as(h & os & fs & _ & _ & _ & _ & _ & _ & Tx & _).
assert(Eq:ts=tx).
{ change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Ts in Tx;now injection Tx. }
subst ts.
destruct(active_withdrawal_one_union initial s t bs pl rows n bo arr tx log builder cell storage off M
At In G Front Prior Slot Zero Run)as(Next & Ptr & Count & _).
pose proof Next as(h' & os' & fs' & _ & _ & _ & _ & _ & _ & Tnext & _).
exists tx,storage;exact(conj Tnext(conj Ptr Count)).
Qed.

Theorem catalog_direct_merge_prefix_with_empty_outer {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached Qz15.entry_call initial merge_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(merge_body,s)=(Some(panSem.Return rv),t) ->
exists mid,reached merge_body s outer_stage mid /\
evaluate(outer_stage,mid)=(Some(panSem.Return rv),t) /\
active_block_transaction_tables mid bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor /\memory mid cell=memory s cell /\
(withdrawal_empty_outer s ->withdrawal_empty_outer mid).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached merge_body s merge_body s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:withdrawal_empty_outer s ->withdrawal_empty_outer s)by auto.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(returning_sequence p0 q0 _ _ _ eq_refl R)as(mid & Run & Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>
lazymatch args with context[panLang.Const(n2w ?off)]=>
assert(At:reached merge_body s (union_field_call off) st)by(eapply reached_child;[exact Start|apply seq_left_run]);
destruct(catalog_direct_union initial st mid bs pl rows n bo arr tx log buf cell directory floor off M
(reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G C Front Prior Run)as(New & Layout & K);
assert(E:withdrawal_empty_outer s ->withdrawal_empty_outer mid)by(
intro Begin;exact(catalog_union_preserves_empty_outer initial st mid bs pl rows n bo arr tx log builder cell off
M (reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G Front Prior Run (Empty Begin)));
clear Empty;rename E into Empty;
assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));
clear Word G C K At;rename W into Word,New into G,Layout into C
end
end;
lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached merge_body s q mid)
by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;
clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word Empty))))).
Qed.
End Qz1f9a.

Module Qz1f9b.
Import Qza01.
Import Qz7ca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz7b0 Qzb Qz7b1.
Import Parameters.
Import Qz15 Qz1e.
Import Qz1e3 Qz1a0.
Import SourceSemantics.
Import Qz2ef Qz26 Qz848 Qz1bd.
Import lemmas.
Import Qz45f Qz12c Qz45e.
Import Qza0.
Import Qza12.
Import Qz89e.
Import alignment.
Import Qzd7b Qzd7f.
Import extra.
Import option.
Import Qz1564 Qzd77.
Import asm.
Import list.
Import alist.
Import Qz9f8.
Import ffi.
Import Qz17ec.
Import Qz9f1.
Import Qz14d4 Qz14ff.
Import Qz145a Qzf0f.
Import Qz1508 Qz1532.
Import Qzd89.
Import Qz13fa.
Import Qz1455.
Import Qz1519 Qz1517.
Import Qz14a5 Qz1480.
Import Qz1528 Qz151f Qz7f8 Qz1515 Qz1514 Qz1513 Qz144c.
Import Qz1537 Qz1553 Qz155e Qz1506 Qz1563 Qz1562 Qz14eb.


Import Qz1564 Qz1f9a Qz144e.
Import Qz7b2.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* incorporate_tx_into_block at a withdrawal merge keeps the active tables and the scan catalog:
   builder account scan (catalog_account_scan invariant), the five unions (catalog_direct_merge_prefix_with_empty_outer),
   and the empty storage stage (empty_outer_tail_frame). *)
Theorem withdrawal_merge_scan_catalog input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_withdrawals)body ->reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(system_incorporate_call,en)=(None,fin) ->lower<=clock fin ->
active_block_transaction_tables en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
pinned_sources en(w_ts w)pins ->
withdrawal_scan_catalog en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
active_block_transaction_tables fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor /\memory fin cell=memory en cell.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(path_code _ _ (proj1 M) _ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
destruct(returning_merge_stages en fin C Merge)as(b & next & tail & z & val & B & Build & B0 & E & E0 & TailRun & Last & Clock).
pose proof(path_code _ _ C _ _ B)as Cb.
destruct(withdrawal_builder_account_stages b next Cb Build)as(first & mid & Here & Entry & Loop & Tail & Exit).

pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(row_binding_member en tx tx_rows fresh (Build_record_table 16 20 24 32) Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:leaf_table_slot b tx 16(table_address item))by(change(leaf_table_slot(state_frame b)tx 16(table_address item));rewrite B0;exact Slot).
assert(Peer:account_write_member en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,state_frame(state_frame x)=state_frame x)
by(intros [];reflexivity).
destruct(withdrawal_key_at_merge en bo arr idx w W
(initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(block_key_address bs))in KeyLow.
change(w2n(block_key_address bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=block_key_address bs)in KeyId;rewrite <-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
active_block_transaction_tables y bs pl rows n bo arr tx log builder /\pinned_sources y tx pins /\
account_write_member y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(state_frame first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en (state_frame en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en) Catalog). }
assert(Step:normal_frame builder_incorporation_call b Q account_scan_body).
{ intros x out r It Body Good Init.
pose proof Init as(Gx & _ & Px & _ & _).
assert(Aw:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ pose proof(captured_account_write_table b x tx (table_address item) Cb Tb SlotB It)as Saved.
intros aw Loc;unfold has_word in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(path_code _ _ Cb _ _ It)as Cx.
refine(checked_normal_frame_control account_scan_body x Q Cx (fun _=>false) account_scan_writer (account_scan_writer_calls _ x Q Cx _) ltac:(intros q X;discriminate X) account_scan_body ltac:(vm_compute;reflexivity) x out r(reached_root _ _) Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run (Gu & Pu & Present & Cell & Current).
unfold listed_builder_call in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame (state_frame u) u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u)) Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & _ & _ & _ & FitTx & BsU & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
assert(Change:exists top more rs zs,w2n h<=w2n top /\directory_growth h parts records zones more rs zs /\
catalog_directory result top directory more rs zs /\catalog_table_snapshot result top bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables result bs pl rows n bo arr tx log builder /\
separated_builder_index result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory result a=memory u a) /\retains_account_write u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup (function_body guestFn_get_code).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) Under))as Mu.
destruct(initialized_withdrawal_key_address input ctxt s0 k body _ u D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
destruct(catalog_indexed_get_code u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly (proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write).
pose proof(indexed_get_code_change input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(separated_builder_index_active u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup (function_body guestFn_idx_start_account).
destruct(owned_catalog_iteration_index_change input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[withdrawal_account_changes map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)account_vector_targets).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup (function_body guestFn_add_balance_change)|lookup_merge_table_body Lookup (function_body guestFn_add_nonce_change)|
lookup_merge_table_body Lookup (function_body guestFn_add_code_change)|lookup_merge_table_body Lookup (function_body guestFn_bal_remove_change)];
cbn[account_vector_targets List.In];tauto. }
refine(catalog_indexed_vector_transfer start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M (declaration_base _ _ _ D) ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(account_scan_vector_query start x u f cmd key bs pl rows n bo arr tx log builder (proj1 M)
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) It) Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:table_address q=table_address item).
{ pose proof(proj1 Px)as SlotI;change(gas_cell x tx 16=Word(table_address item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(account_write_member_in_group x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q (in_or_app _ _ _ (or_intror Member))))as Qready.
pose proof(proj1(proj1 All item (in_or_app _ _ _ (or_intror InI))))as Iready.
pose proof(reusable_address_unique x h0 h0 q item (fresh_instance_is_reusable x h0 q Qready)
(fresh_instance_is_reusable x h0 item Iready) EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write).
split;[exact GroupResult|split;[exact(pinned_sources_frame u result tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Run)) Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _ (or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result (state_frame result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(catalog_address_floor_after_growth h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|].
exact(withdrawal_scan_regions_grow h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia) FitTx ltac:(lia) ltac:(lia) ltac:(lia) Regions). }
pose proof(normal_frame_loop builder_incorporation_call b Q outer_guard account_scan_body Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm & Pins & _ & Value & Sm).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:withdrawal_empty_outer mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0 (Exit Empty))as EqTail.
assert(Gt:active_block_transaction_tables tail bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(state_frame mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid))) Sm)as St.
assert(Et:withdrawal_empty_outer tail)by(change(withdrawal_empty_outer(state_frame tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(state_frame tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(catalog_direct_merge_prefix_with_empty_outer start tail z bs pl rows n bo arr tx log buf cell directory floor val
M (reached_trans _ _ _ _ _ _ ToMerge E) Gt St Low Before TailRun)as(m2 & _ & Eval2 & G2 & S2 & K2 & EI).
pose proof(empty_outer_tail_frame m2 z val(EI Et)Eval2)as Ez.
split;[|split].
- change(active_block_transaction_tables(state_frame fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(active_block_transaction_tables(state_frame z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(state_frame(state_frame fin)=state_frame z);rewrite Last;reflexivity.
- change(memory(state_frame fin)cell=memory en cell);rewrite Last.
change(memory(state_frame z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
Qed.
End Qz1f9b.

Module Qz1f9c.
Import Qz197.
Import Qza01.
Import Qz7ca Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb Qz432 Qz84f.
Import Parameters.
Import Qz9af Qz9b0 Qz15 Qzc7 Qz1e Qz11.
Import Qz1e3 Qz342 Qz9c9.
Import SourceSemantics.
Import Qz2ef Qz26.
Import lemmas.
Import Qz45f Qz12c.
Import Qz2c1.
Import Qzd39.
Import Qzd71.
Import Qzd02.
Import alignment.
Import Qza27.
Import extra.
Import option.
Import Qz150d Qzd77.
Import Qz1583.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qz9ab.
Import Qzd14.
Import Qz17ec.
Import Qzd6e.
Import Qz14bb.
Import Qzd37.
Import Qz1532.
Import Qzd89.
Import Qzdf9.
Import Qz1f86.
Import Qz5cd.
Import Qz1f8a.
Import Qz1492.
Import Qz1493.
Import Qz14a4.
Import Qz1f94.
Import Qz151a Qz13fa.
Import Qz157a Qz1f98.
Import Qz10d5 Qz1750.
Import Qz15ad.
Import Qz1710.

Import Qz1f99.


Import Qz1f9b Qz18d0 Qz1519 Qz1517 Qz1f92 Qz1455.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).

Definition merge_key_scope k:=if bool_decide(k=strlit "bal_key_buf" \/k=strlit "bo")then after_builder_name else after_init_name.
Example merge_catalog_key_checks:
forallb(fun k=>forallb(Qz257.entry_ok k(merge_key_scope k))(functions guestAst) &&keeps_key k(merge_key_scope k)withdrawal_merge)
[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf";strlit "bo"]=true.
Proof. vm_compute;reflexivity. Qed.

Lemma output_fields_kept {F}(s t:state 64 F)bo arr idx:
output_fields s bo(w2n arr+128)[(56,arr);(64,idx)] ->FLOOKUP(globals t)(strlit "bo")=FLOOKUP(globals s)(strlit "bo") ->
memaddrs t=memaddrs s ->(forall a,List.In a[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory t a=memory s a) ->
allocated_through(w2n arr+128)(globals t) ->output_fields t bo(w2n arr+128)[(56,arr);(64,idx)].
Proof.
intros(B & Gap & _ & Fs) Gb D Mem Al;split;[rewrite Gb;exact B|split;[exact Gap|split;[exact Al|]]].
intros off x In;destruct(Fs off x In)as(Le & Sa & Ga);split;[exact Le|split;[rewrite D;exact Sa|]].
unfold gas_cell in *;rewrite Mem;[exact Ga|].
destruct In as[E|[E|[]]];injection E as <- <-;cbn[List.In];tauto.
Qed.

(* WD with the merge discharged: only the payload words, the two output-field words across the merge,
   the pl local and the later system target remain. *)
End Qz1f9c.

Module Qz1f9d.
Import Qz197.
Import Qza01.
Import Qz7ca Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb Qz84f.
Import Parameters.
Import Qz9af Qz9b0 Qz15 Qzc7 Qz1e Qz11.
Import Qz1e3 Qz342 Qz9c9.
Import SourceSemantics.
Import Qz2ef Qz26.
Import lemmas.
Import Qz45f Qz12c Qz45e.
Import Qz2c1.
Import Qzd39.
Import Qzd71.
Import Qzd02.
Import alignment.
Import Qza27.
Import extra.
Import option.
Import Qz150d Qzd77.
Import Qz1583.
Import asm.
Import list.
Import alist.
Import Qz9f8 Qzaff.
Import ffi.
Import Qz9ab.
Import Qzd14.
Import Qz17ec.
Import Qzd6e.
Import Qz14bb.
Import Qzd37.
Import Qz1532.
Import Qzd89.
Import Qzdf9.
Import Qz1f86.
Import Qz5cd.
Import Qz1f8a.
Import Qz1492.
Import Qz1493.
Import Qz14a4.
Import Qz1f94.
Import Qz151a Qz13fa.
Import Qz157a Qz1f98.
Import Qz10d5 Qz1750.
Import Qz15ad.
Import Qz1710.

Import Qz1f99.


Import Qz1f9b Qz18d0 Qz1519 Qz1517 Qz1f92 Qz1455.
Import Qz1f9c Qz1f93 Qzaff Qz15af.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).

Example merge_bs_check:forallb(Qz257.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\
keeps_key(strlit "bs")after_init_name withdrawal_merge=true.
Proof. vm_compute;split;reflexivity. Qed.

(* withdrawal_call_catalog_merged with PAY reduced: the payload words come from the call entry through the fresh
   frame and the withdrawal loop (withdrawal_loop_earlier_word); only the four early cells across the merge,
   sponge<=pl and the nibble-buffer order remain. *)
End Qz1f9d.

Module Qz1f9e.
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
Import alignment.
Import Qzdfc Qzd75.
Import Parameters.
Import Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1.
Import Qz7b0 Qz14a5 Qz14bb Qz1523 Qz145a Qze00 Qz13fc Qz1456 Qzd77.
Import Qz1547 Qz1532 Qz1549 Qz1509 Qz1552 Qz1531 Qz1508 Qz14eb Qz14d4 Qz1507 Qz1551 Qz153b Qz1541 Qz1546 Qz1539 Qz14d1 Qz14d2 Qz1501.
Import Qz1506.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qzb49 Qzb33.
Import Qz1d1 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz348 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f.
Import Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qzc4.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz1db.
Import SourceSemantics.
Import Qz26 Qz462 Qz9e1 Qz847 Qz849 Qz7f3 Qz459 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qzb0 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9.
Import Qzc82 Qzc8b.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1 Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a.
Import Qzce5 Qz208.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa.
Import Qza01 Qzc44.
Import Qzd73 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qz5bd.
Import Qz80c Qza11 Qz80b.
Import Qz9a8.
Import Qzd8a.
Import Qzd97.
Import Qzdfb Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import Qza07 Qzd5.
Import Qze0e.
Import Qz1445.
Import Qz1505.
Import Qz1548.
Import Qz1553 Qz1549.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* Any catalog-protected region is framed across a directory vector change (add_*_change / bal_remove_change). *)
Lemma catalog_vector_region_frame {F}(s:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0:
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones b0 len0 ->
aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
has_word s(strlit "addr")key ->w2n key+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20 ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
framed_directory_entry s(sender_snapshot(contained_word b0 len0)(memory s)).
Proof.
intros Dir Snapshot Prot Align Bound Addr AddrFit Key B Y Group.
pose proof Snapshot as(os & fs & O & Fs & Both & Sep).
destruct(record_groups_agree s hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B Y Group)as(<- & <-).
refine(directory_from_iterator_key s hp directory key segments (catalog_regions records zones) _ bs pl rows n bo arr tx log builder os fs
(catalog_directory_resident s hp directory segments records zones Dir) Align Bound Addr AddrFit Key O Fs Both _ _ _).
- intros peer b len In S;assert(R:List.In peer(os++fs))by(apply in_or_app;right;exact In);exact(proj1(Sep peer R b len S)).
- intros a A;exact(proj1(catalog_protected_word segments records zones b0 len0 a Prot A)).
- intros a A;exact(proj2(catalog_protected_word segments records zones b0 len0 a Prot A)).
Qed.

Theorem vector_region_kept {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv b0 len0:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones b0 len0 ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
forall a,contained_word b0 len0 a ->memory z a=memory u a.
Proof.
intros builder M Base Root Names Look Bsite At Run Group Dir Snapshot Prot Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(path_code _ _ (proj1 Mb) _ _ At)as C.
assert(Vec:List.In f builder_vector_changes)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f Qz14a5.withdrawal_account_changes)by(cbn[Qz14a5.withdrawal_account_changes map List.In]in *;tauto).
pose proof(account_vector_body f vs cmd ls rt Full Vec Look)as Vbody.
pose proof Group as(front & old & fresh & H & A & Hi & BL & TL & _ & _ & B & T & _ & Gr & _).
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as <-;pose proof(proj1 Dir)as H.
assert(Bound:96<=w2n hp<=w2n heap_limit).
{ destruct Prot as((p & len & Seg & _) & _).
pose proof(proj1(proj2(proj2(proj2 Dir)))p len Seg)as(Lo & Wide & Top);lia. }
set(frame:=sender_snapshot(contained_word b0 len0)(memory u)).
assert(Key:exists key,has_word u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_nonce_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(vector_code_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_remove_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
pose proof(catalog_vector_region_frame u hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0
Dir Snapshot Prot A Bound K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(function_body guestFn_bal_ensure_account)x ->framed_directory_entry x frame)
by(intros x Here;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(removal_lookup false)x ->resident_directory_entry x frame)
by(intros x Here;apply framed_directory_readable;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_intror eq_refl))).
intros a In.
refine(directory_vector_change start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run a In).
intros x Here;exact(directory_removal_layout cmd start en u x frame Vbody (proj1 M) Root (reached_trans _ _ _ _ _ _ Bsite At) Removal Here).
Qed.
End Qz1f9e.

Module Qz1f9f.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz1c0 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1.
Import panLang.
Import Qz9a9 Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Import Qz9d8.
Import Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qza1 Qz1dd Qz2ef Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84 Qzd7f Qza01.
Import Qz14bb Qz1522 Qz1524 Qz1526 Qze85.
Import Qz1505 Qz14f9 Qz14d4 Qz14eb Qz143a Qz1445 Qzc41.
Import Qz1529 Qz152c Qz1508.
Import Qz1533 Qz1532 Qz1536.
Import Qz1506 Qzd79 Qzd78.

Import Qz1537.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(function_body guestFn_get_code).

(* get_code keeps the block-output words bo..bo+72 (journal_output_regions owned by the block tables). *)
Theorem catalog_indexed_get_code_output {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=block_key_address bs in mapped s ->catalog_directory s hp tab segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
w2n buf+52<=w2n bo ->w2n bo+72<=dimword 64 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top tab more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall a,contained_word bo 72 a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away BoAfter BoFit Run.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
refine(catalog_get_code s t hp tab segments records zones buf rv
(fun x stop more=>catalog_table_snapshot x stop bs pl rows n bo arr tx log builder more records zones /\
active_block_transaction_tables x bs pl rows n bo arr tx log builder /\
separated_builder_index x bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s x bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\
(forall a,contained_word bo 72 a ->memory x a=memory s a))
M Dir Sk ltac:(pose proof(w2n_lt tx);lia) Covered Away (conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))))) _ _ Run).
- intros x y stop more Grow Data Dom Byte (Snap & Gr & Ix & Retained & Earlier & Out).
assert(Keep:unchanged_around_bytes x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(catalog_snapshot_frame_with_write x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia) Dom Byte Keep)
as(Tables & Retains).
split;[exact Tables|].
split.
+ exact(active_storage_key_frame x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+ split.
* exact(separated_storage_key_index_frame x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
intros a I;rewrite(f_equal fst Data:memory y=memory x);exact(Out a I).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(active_storage_key_frame s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(separated_storage_key_index_frame s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(catalog_snapshot_frame_with_write s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU & Retained).
destruct(catalog_code_mark u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+ exact(proj1(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+ split.
* exact(catalog_index_code_mark u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu (proj1 Progress) Fit Key Mark).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
split.
2:{ intros a I.
assert(OutReg:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bo 72)
by(left;unfold withdrawal_block_regions;right;right;right;left;left;right;left;auto).
rewrite(Words _ _ a OutReg I);apply W;right;unfold contained_word in I;lia. }
intros a L E.
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx
(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz1f9f.

Module Qz1fa0.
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
Import Qz15d5 Qz1454 Qz144e Qz144c.
Import Qz15df Qz15dd Qz1564 Qz1509 Qz14eb Qz14d4 Qz1508 Qz1532 Qzd77 Qz2c1.

Import Qz1f9a.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* The five unions keep the block-output words bo..bo+72 (owned regions of the block table group). *)
Theorem catalog_direct_union_out {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached Qz15.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(union_field_call off,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\memory t cell=memory s cell /\
(forall a,contained_word bo 72 a ->memory t a=memory s a).
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(matched_withdrawal_rows off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)
as(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
destruct(indexed_catalog_group_union initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val
directory parts records zones M (reached_child _ _ _ _ _ _ At Edge) Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)
as(top & more & Grow & Growth & Final & New & Snap' & Ix' & Words).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- split.
+ change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;apply(Words (n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
+ intros a I;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;apply(Words bo 72);[|exact I].
left;unfold withdrawal_block_regions;right;right;right;left;left;right;left;auto.
Qed.

Theorem catalog_direct_merge_prefix_out {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached Qz15.entry_call initial merge_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(merge_body,s)=(Some(panSem.Return rv),t) ->
exists mid,reached merge_body s outer_stage mid /\
evaluate(outer_stage,mid)=(Some(panSem.Return rv),t) /\
active_block_transaction_tables mid bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor /\memory mid cell=memory s cell /\
(withdrawal_empty_outer s ->withdrawal_empty_outer mid) /\
(forall a,contained_word bo 72 a ->memory mid a=memory s a).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached merge_body s merge_body s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:withdrawal_empty_outer s ->withdrawal_empty_outer s)by auto.
assert(OutW:forall a,contained_word bo 72 a ->memory s a=memory s a)by reflexivity.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(returning_sequence p0 q0 _ _ _ eq_refl R)as(mid & Run & Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>
lazymatch args with context[panLang.Const(n2w ?off)]=>
assert(At:reached merge_body s (union_field_call off) st)by(eapply reached_child;[exact Start|apply seq_left_run]);
destruct(catalog_direct_union_out initial st mid bs pl rows n bo arr tx log buf cell directory floor off M
(reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G C Front Prior Run)as(New & Layout & K & KO);
assert(E:withdrawal_empty_outer s ->withdrawal_empty_outer mid)by(
intro Begin;exact(catalog_union_preserves_empty_outer initial st mid bs pl rows n bo arr tx log builder cell off
M (reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G Front Prior Run (Empty Begin)));
clear Empty;rename E into Empty;
assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));
assert(WO:forall a,contained_word bo 72 a ->memory mid a=memory s a)by(intros a I;exact(eq_trans(KO a I)(OutW a I)));
clear Word G C K KO At OutW;rename W into Word,New into G,Layout into C,WO into OutW
end
end;
lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached merge_body s q mid)
by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;
clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word(conj Empty OutW)))))).
Qed.
End Qz1fa0.

Module Qz1fa1.
Import Qza01.
Import Qz7ca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz7b0 Qzb Qz7b1.
Import Parameters.
Import Qz15 Qz1e.
Import Qz1e3 Qz1a0.
Import SourceSemantics.
Import Qz2ef Qz26 Qz848 Qz1bd.
Import lemmas.
Import Qz45f Qz12c Qz45e.
Import Qza0.
Import Qza12.
Import Qz89e.
Import Qz819.
Import alignment.
Import Qzd7b Qzd7f.
Import extra.
Import option.
Import Qz1564 Qzd77.
Import asm.
Import list.
Import alist.
Import Qz9f8.
Import ffi.
Import Qz17ec.
Import Qz9f1.
Import Qz14d4 Qz14ff.

Import Qz145a Qzf0f.
Import Qz1508 Qz1532 Qz14f9.
Import Qzd89.
Import Qz13fa.
Import Qz1455.
Import Qz1501.
Import Qz1519 Qz1517.
Import Qz14a5 Qz1480.
Import Qz1528 Qz151f Qz7f8 Qz1515 Qz1514 Qz1513 Qz144c.
Import Qz1553 Qz155e Qz1506 Qz1563 Qz1562 Qz1534 Qz14eb.
Import Qz144e.

Import Qz1f9e Qz1f9f Qz1fa0 Qz1509.
Import Qz7b2.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* The scan catalog with its directory segments exposed, plus the protected block-output region on the same segments. *)
Definition scan_out {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones /\
separated_builder_index s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\
catalog_protected_region segments records zones bo 88.
Lemma scan_out_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
scan_out s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp & segments & records & zones & D & S & I & Fl & B & R & _);exists hp,segments,records,zones;exact(conj D(conj S(conj I(conj Fl(conj B R))))). Qed.
Lemma scan_out_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
state_frame t=state_frame s ->scan_out s bs pl rows n bo arr tx log buf cell directory floor ->scan_out t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Prot).
exists hp,segments,records,zones;split;[exact(catalog_directory_same_frame s t hp directory segments records zones Frame Dir)|].
split;[change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones);rewrite Frame;exact Snap|].
split;[exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix)|].
exact(conj Floor(conj Bound(conj Regions Prot))).
Qed.

(* withdrawal_merge_scan_catalog with the block-output words bo..bo+72 framed across incorporate_tx_into_block,
   given the protected output region in the merge-entry scan catalog and the idx_start_account frame. *)
End Qz1fa1.

Module Qz1fa2.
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
Import extra.
Import option.
Import Qz1564.
Import asm.
Import list.
Import alist.
Import ffi.


Import Qz1fa1 Qz1765 Qz1507 Qz1509.
Open Scope N_scope.

(* Any scan catalog yields scan_out: extend its segments with the early region [88,bo+88), which lies below the
   catalog floor (as in PriorCatalogAtEarlierWord); all existing protections are retained. *)
Lemma retain_region parts records zones prefix len b bytes:
catalog_protected_region parts records zones b bytes ->
catalog_protected_region (protect_early_region parts prefix len) records zones b bytes.
Proof. intros((q & n & Known & Lo & Hi) & Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart]. Qed.
Lemma retain_separates parts records zones prefix len r:
catalog_separates_table parts records zones r ->catalog_separates_table(protect_early_region parts prefix len)records zones r.
Proof. intros Sep b len0 Seg;exact(retain_region parts records zones prefix len b len0(Sep b len0 Seg)). Qed.

Theorem scan_out_of_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n bo ->w2n bo+88<=floor ->
scan_out s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segs & recs & zones & Dir & Snap & Ix & Floor & Bound & Regions) Lo Hi.
destruct(protect_catalog_prefix s hp directory segs recs zones floor bo 88 Dir Floor Lo ltac:(lia) Hi Bound)as(D & P).
set(prefix:=bo);set(len:=88)in *.
set(more:=protect_early_region segs prefix len)in *.
exists hp,more,recs,zones;split;[exact D|split].
- destruct Snap as(old & fresh & O & Fs & G & Sep);exists old,fresh;split;[exact O|split;[exact Fs|split;[exact G|]]].
intros item In;exact(retain_separates segs recs zones prefix len item(Sep item In)).
- split.
+ intros h old fresh H O Fs G;destruct(Ix h old fresh H O Fs G)as(r & N & W & Ord & R & A1 & A2 & Sep).
exists r;exact(conj N(conj W(conj Ord(conj R(conj A1(conj A2(retain_separates segs recs zones prefix len r Sep))))))).
+ split;[exact Floor|split;[exact Bound|split]].
* unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(retain_region _ _ _ prefix len _ _ A1)(conj(retain_region _ _ _ prefix len _ _ A2)(conj(retain_region _ _ _ prefix len _ _ A3)
(conj(retain_region _ _ _ prefix len _ _ A4)(retain_region _ _ _ prefix len _ _ A5))))).
* exact P.
Qed.
End Qz1fa2.

Module Qz1fa3.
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
Import Qz1456.
Import Qz80b Qzd8a Qzd97 Qz9a8 Qzd89.
Import Qz1501 Qze0f Qz9a9 Qz1455.
Import Qz150e.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* record_pre_state_read with a transaction-table key keeps every owned word of the block/transaction table group. *)
Theorem block_mark_from_peer_owned {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Addr Fit Query Run.
pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
destruct(active_block_peer_set en fin bs pl rows n bo arr tx log builder row (table_address item) addr (n2w 1) rv Me Ge Member Se T K V Fit Q Body)as(New & Words & _).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
intros b len a Own C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a Own C).
Qed.
End Qz1fa3.

Module Qz1fa4.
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
Import Qz80b Qzd8a Qzd97 Qz9a8 Qzd89.
Import Qz1501 Qze0f Qz9a9 Qz1455.
Import SourceSemantics.
Import Qz150e Qze78 Qz1456 Qz1510 Qzd0f Qz9cc Qzd22 Qzd2e Qz7ca Qz45e Qz9f8 Qz26 Qza14.

Import Qz1511 Qz1fa3.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).

(* block_lookup_tail inside idx_start_account keeps owned block/transaction-group words above the nibble buffer and sponge. *)
Theorem withdrawal_lookup_owned input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->
w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->memory t a=memory s a.
Proof.
intros D start Root At Nib NibBs SpBs G Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cs.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr rv (reached_root _ _) Cs Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->
w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->memory(state_frame t)a=memory s a).
rewrite Fr;split;[exact G|reflexivity].
- destruct(block_mark_from_peer_owned en fin bs pl rows n bo arr tx log builder addr val
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))
ltac:(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G) Arg Fit
ltac:(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query) Mark)as(New & Keep).
assert(Gb:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_ & _ & _ & Closed & Key).
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
pose proof Gb as(hp & xs & ys & H & Al & Max & BL & TL & _ & _ & _ & _ & _ & _ & Bounds).
split.
+ change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit.
exact(withdrawal_group_witness_return input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv D Full Nb NibBs U P Gb SpBs Read Time).
+ intros b len a Own C NibA SpA.
destruct(Bounds b len Own)as(_ & _ & Top).
pose proof(witness_word_kept before last a rv (path_code _ _ (proj1 M) _ _ Full)
(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Full H Max ltac:(unfold contained_word in C;lia) Nb NibA SpA U P Read Time) Read)as W.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Eq.
change(memory last a=memory en a);rewrite W;change(memory(state_frame before)a=memory en a);rewrite Back;exact(Keep b len a Own C).
Qed.
End Qz1fa4.

Module Qz1fa5.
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
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzdfc Qzd75.
Import Parameters.
Import Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz257 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz15 Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1.
Import Qz14b4 Qz13fb Qz13fc Qz146e Qz14af Qz1456 Qz123c Qzd81 Qz146d Qz13f8.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1457 Qz14b6 Qz7db Qz7d2.
Import Qz14b7 Qz14b9 Qzdff Qzd8d Qze0d Qz209 Qz819 Qz257.
Import Qz14ba Qz14bb Qz1a78.
Theorem withdrawal_index_alloc_output {F}(s t:state 64 F) bs pl rows n bo arr tx log buf rv:
mapped s -> has_word s(strlit "kb")buf ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
active_builder_index s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf ->
w2n bo+72<=w2n arr -> w2n bo+72<=w2n buf -> w2n buf+64<=w2n tx ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->
forall a,contained_word bo 72 a ->memory t a=memory s a.
Proof.
intros M KB Group Index BoArr BoBuf BufTx Run a Cell.
pose proof Group as(hp & old & fresh & H & Al & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx bo 72)
by(left;unfold withdrawal_block_regions;right;right;right;left;left;right;left;auto).
destruct(Bounds bo 72 Own)as(Low & _ & End).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Rest).
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
refine(allocated_builder_index_word false alloc_body s s t a buf hp rv M Fit _ H _ Max _ (reached_root _ _) KB Run);
try solve[unfold contained_word in Cell;lia].
intros vs cmd ls rt en fin val Look Site Do.
lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(builder_fill_setter_source false s en (proj1 M) Site)as(tab & key & value & Global & Tab & Key & Val).
destruct(observed_output_floor table_set_entry_observer alloc_body s en setter (w2n hp)
setter_floor_checked (proj1 M) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Site eq_refl)as(h & Heap & Grow & Limit).
destruct(incoming_index_destination s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf M KB Fit Group
(active_index_before_allocation _ _ _ _ _ _ _ _ _ _ _ Index) hp old fresh H B T Gr en tab h Site Global Heap)
as(q & Address & Ready & Apart).
rewrite(proj2(reached_keeps_key _ _ (proj1 fill_preserves_builder_index) _ _ _ _ (proj1 M)(proj2 fill_preserves_builder_index) Site)),Name in Global.
injection Global as <-.
assert(Tq:has_word en(strlit "t")(table_address q))by(rewrite Address;exact Tab).
assert(Early:w2n bo+72<=w2n(table_address q))by(rewrite Address;lia).
exact(reusable_set_earlier_segment en fin h q key value val bo 72 a Ready Heap Limit
(path_mapped _ _ _ _ M Site) Tq Key Val Do Low ltac:(lia) Early Cell).
Qed.
End Qz1fa5.

Module Qz1fa6.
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
Import Qz80b Qzd8a Qzd97 Qz9a8 Qzd89.
Import Qz1501 Qze0f Qz9a9 Qz1455.
Import SourceSemantics.
Import Qz150e Qze78 Qz1456 Qz1510 Qzd0f Qz9cc Qzd22 Qzd2e Qz7ca Qz45e Qz9f8 Qz26 Qza14.
Import Qz1511 Qz1fa3.
Import Qz14b5.
Import Qz45f Qz14b6 Qz1512 Qz13fa Qz13fb Qz146e.
Import Qz1554 Qz1555 Qz14bb Qz14ba Qz14b7 Qzd77.
Import alignment.
Import Parameters.
Import Qz1556 Qz1557 Qz155c Qz1532 Qz1534 Qz14f9 Qz14d4 Qz1508 Qz14eb Qz1509 Qz14ff.
Import Qz1506.
Import Qz13f7 Qz13f8.
Import extra.
Import asm.
Import Qz1d5 Qz19d Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Import Qz13ef Qz171 Qzbf Qz22.
Import Qz13f0 Qz8e Qz192 Qz76.
Import Qz13f3 Qz13f4 Qzc4 Qz1c6 Qz970 Qz3c6 Qz10c4 Qz822 Qzb0.
Import Qz197 Qz13f6 Qzc41 Qz1e2.
Import Qz665.
Import Qz1fa4 Qz155d Qz13f7 Qza14.
Import Qz1fa5.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).

(* IDX assembly: idx_start_account keeps the block-output words bo..bo+72, via the invariant hooks of
   initialized_catalog_index_transfer_invariant with I x := forall a,contained_word bo 72 a ->memory x a=memory s a.
   Hook (i) key pieces: builder_key_piece_frame (bo+72<=buf). Hook (ii) block_lookup_tail: withdrawal_lookup_owned.
   Hook (iii) index_record_alloc false: withdrawal_index_alloc_output. *)
Theorem withdrawal_index_output input ctxt s0 k s t bs pl rows n bo arr tx log buf nib (cell:word 64) pins lower rv
hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start index_body s ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
index_item_inputs s bs pl rows n bo arr tx log builder ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs<=w2n bo ->w2n bo+72<=w2n buf ->
w2n bo+72<=w2n arr ->
forall a,contained_word bo 72 a ->memory t a=memory s a.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut
BsBo BoBuf BoArr.
set(I:=fun x:state 64 HostMemory.HostMemory=>forall a,contained_word bo 72 a ->memory x a=memory s a).
assert(OwnBo:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bo 72)
by(left;unfold withdrawal_block_regions;right;right;right;left;left;right;left;auto).
refine(proj1(initialized_catalog_index_transfer_invariant input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor I D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut
ltac:(intros a _;reflexivity) _ _ _)).
- intros p x y Piece Mx Kx Gx Ev Ix a C.
destruct(builder_key_piece_frame x y buf p Piece(proj1 Mx)Kx ltac:(pose proof(w2n_lt tx);lia)Ev)as(_ & Around).
change(memory y a=memory s a);rewrite(Around a ltac:(unfold contained_word in C;lia));exact(Ix a C).
- intros x y addr val At Gx Ax Fx Qx Ev Ix a C.
assert(Time:lower<=clock y)by(pose proof(reached_return_time _ _ _ _ At)as E;rewrite Run,Ev in E;cbn[snd]in E;lia).
destruct(withdrawal_lookup_owned input ctxt s0 k s x y bs pl rows n bo arr tx log builder addr nib lower val D Root At Nib
ltac:(lia) ltac:(lia) Gx Ax Fx Qx U P Ev Time)as(_ & Keep).
change(memory y a=memory s a);rewrite(Keep bo 72 a OwnBo C ltac:(unfold contained_word in C;lia) ltac:(unfold contained_word in C;lia));exact(Ix a C).
- intros x y val At Kx Gx Ix Ev Ix0 a C.
change(memory y a=memory s a);assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
rewrite(withdrawal_index_alloc_output x y bs pl rows n bo arr tx log buf val
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) At) Kx Gx Ix BoArr BoBuf Hi Ev a C);exact(Ix0 a C).
Qed.
End Qz1fa6.

Module Qz1fa7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz819 Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qzb Qzd Qzf Qz257.
Import Qzd89.
Import Qz1455.
Import SourceSemantics.
Import Qz1456 Qz7ca Qz45e Qz9f8 Qz26 Qza14.
Import Qz13fa.
Import Qz1519 Qz1517 Qz151a Qz8a5 Qzaff Qz7b0 Qz7b1.
Import Qz1480 Qz1521 Qzd77.
Import alignment.
Import Qz1532 Qz14d4 Qz1508 Qz1509 Qz14ff.
Import Parameters.
Import extra.
Import asm.
Import Qz1fa6.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).

(* owned_catalog_iteration_index_change with the block-output frame: idx_start_account keeps bo..bo+72
   (FirstIndexOutput.withdrawal_index_output with the lead's allocation hook), given bs<=bo, bo+72<=buf, bo+72<=arr. *)
Theorem owned_index_output input ctxt s0 k body en fin w pl rows n bo arr idx buf (cell:word 64) pins (nib:word 64) lower b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_withdrawals)body ->
reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(system_incorporate_call,en)=(None,fin) ->lower<=clock fin ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x index_body u ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x (w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->pinned_sources u(w_ts w)pins ->
separated_builder_index u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
w2n(w_bs w)<=w2n bo ->w2n bo+72<=w2n buf ->w2n bo+72<=w2n arr ->
forall a,contained_word bo 72 a ->memory z a=memory u a.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ Cs _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)builder_key=Some(ValWord buf)).
{ rewrite(withdrawal_reached_builder_key body u _ Ce Full),<-(withdrawal_reached_builder_key body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cm (eq_refl:keeps_key nibble_key after_mpt_calls system_incorporate_call=true) Hit));exact Nib. }
destruct(withdrawal_key_at_merge en bo arr idx w W (initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
refine(withdrawal_index_output input ctxt s0 k u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w) buf nib cell pins lower val
hp directory segments records zones floor D (reached_trans _ _ _ _ _ _ Root Full) Key Ni NL Floor Before ltac:(lia) Align Hi(withdrawal_pinned_transaction_rows pins Off)G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _ BsBo BoBuf BoArr).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
exact(iteration_index_item_operand start x u pre (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) buf M (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ B It))) Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia) HH).
-
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End Qz1fa7.

Module Qz1fa8.
Import Qz7b2.
Import Qza01.
Import Qz7ca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz7b0 Qzb Qz7b1.
Import Parameters.
Import Qz15 Qz1e.
Import Qz1e3 Qz1a0.
Import SourceSemantics.
Import Qz2ef Qz26 Qz848 Qz1bd.
Import lemmas.
Import Qz45f Qz12c Qz45e.
Import Qza0.
Import Qza12.
Import Qz89e.
Import Qz819.
Import alignment.
Import Qzd7b Qzd7f.
Import extra.
Import option.
Import Qz1564 Qzd77.
Import asm.
Import list.
Import alist.
Import Qz9f8.
Import ffi.
Import Qz17ec.
Import Qz9f1.
Import Qz14d4 Qz14ff.
Import Qz1509.
Import Qz145a Qzf0f.
Import Qz1508 Qz1532.
Import Qzd89.
Import Qz13fa.
Import Qz1455.
Import Qz1501.
Import Qz1519 Qz1517.
Import Qz14a5 Qz1480.
Import Qz1528 Qz151f Qz7f8 Qz1515 Qz1514 Qz1513 Qz144c.
Import Qz1553 Qz155e Qz1506 Qz1563 Qz1562 Qz14eb.
Import Qz144e.
Import Qz1f9e Qz1f9f Qz1fa0 Qz1fa1 Qz1fa7.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* withdrawal_merge_output with [IDX] discharged by owned_index_output (lead allocation hook, 953c10d0). *)
Theorem withdrawal_merge_output_idx input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_withdrawals)body ->reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(system_incorporate_call,en)=(None,fin) ->lower<=clock fin ->
active_block_transaction_tables en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
pinned_sources en(w_ts w)pins ->
scan_out en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
active_block_transaction_tables fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor /\memory fin cell=memory en cell /\
(forall a,contained_word bo 72 a ->memory fin a=memory en a).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(path_code _ _ (proj1 M) _ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
destruct(returning_merge_stages en fin C Merge)as(b & next & tail & z & val & B & Build & B0 & E & E0 & TailRun & Last & Clock).
pose proof(path_code _ _ C _ _ B)as Cb.
destruct(withdrawal_builder_account_stages b next Cb Build)as(first & mid & Here & Entry & Loop & Tail & Exit).

pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(row_binding_member en tx tx_rows fresh (Build_record_table 16 20 24 32) Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:leaf_table_slot b tx 16(table_address item))by(change(leaf_table_slot(state_frame b)tx 16(table_address item));rewrite B0;exact Slot).
assert(Peer:account_write_member en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,state_frame(state_frame x)=state_frame x)
by(intros [];reflexivity).
destruct(withdrawal_key_at_merge en bo arr idx w W
(initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(block_key_address bs))in KeyLow.
change(w2n(block_key_address bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=block_key_address bs)in KeyId;rewrite <-KeyId;lia. }
assert(BoAfter:w2n(block_key_address bs)+52<=w2n bo).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BL0 & LB0 & _).
change(w_buf w=block_key_address bs)in KeyId;rewrite <-KeyId;lia. }
assert(BoTx:w2n bo+88<=w2n tx).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BA0 & AT0 & _);lia. }
assert(BoFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(BsBo:w2n bs<=w2n bo)by lia.
assert(BoArr:w2n bo+72<=w2n arr).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BA1 & _);lia. }
assert(BoBuf:w2n bo+72<=w2n buf)by lia.
set(Q:=fun y:state 64 HostMemory.HostMemory=>
active_block_transaction_tables y bs pl rows n bo arr tx log builder /\pinned_sources y tx pins /\
account_write_member y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
scan_out y bs pl rows n bo arr tx log buf cell directory floor /\(forall a,contained_word bo 72 a ->memory y a=memory en a)).
assert(Start:Q(state_frame first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
split;[exact(scan_out_frame en (state_frame en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en) Catalog)|intros;reflexivity]. }
assert(Step:normal_frame builder_incorporation_call b Q account_scan_body).
{ intros x out r It Body Good Init.
pose proof Init as(Gx & _ & Px & _ & _).
assert(Aw:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ pose proof(captured_account_write_table b x tx (table_address item) Cb Tb SlotB It)as Saved.
intros aw Loc;unfold has_word in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(path_code _ _ Cb _ _ It)as Cx.
refine(checked_normal_frame_control account_scan_body x Q Cx (fun _=>false) account_scan_writer (account_scan_writer_calls _ x Q Cx _) ltac:(intros q X;discriminate X) account_scan_body ltac:(vm_compute;reflexivity) x out r(reached_root _ _) Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run (Gu & Pu & Present & Cell & Current & OutU).
unfold listed_builder_call in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(scan_out_frame (state_frame u) u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u)) Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions & ProtBo).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & _ & _ & _ & FitTx & BsU & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
assert(Change:exists top more rs zs,w2n h<=w2n top /\directory_growth h parts records zones more rs zs /\
catalog_directory result top directory more rs zs /\catalog_table_snapshot result top bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables result bs pl rows n bo arr tx log builder /\
separated_builder_index result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory result a=memory u a) /\retains_account_write u result bs pl rows n bo arr tx log builder /\
(forall a,contained_word bo 72 a ->memory result a=memory u a)).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup (function_body guestFn_get_code).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) Under))as Mu.
destruct(initialized_withdrawal_key_address input ctxt s0 k body _ u D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
destruct(catalog_indexed_get_code_output u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly (proj1 CodeOwned)(proj2 CodeOwned)BoAfter BoFit Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write & _ & OutG).
pose proof(indexed_get_code_change input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(separated_builder_index_active u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write OutG)))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup (function_body guestFn_idx_start_account).
destruct(owned_catalog_iteration_index_change input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write(owned_index_output input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr))))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[withdrawal_account_changes map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)account_vector_targets).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup (function_body guestFn_add_balance_change)|lookup_merge_table_body Lookup (function_body guestFn_add_nonce_change)|
lookup_merge_table_body Lookup (function_body guestFn_add_code_change)|lookup_merge_table_body Lookup (function_body guestFn_bal_remove_change)];
cbn[account_vector_targets List.In];tauto. }
assert(Operand:forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(account_scan_vector_query start x u f cmd key bs pl rows n bo arr tx log builder (proj1 M)
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) It) Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:table_address q=table_address item).
{ pose proof(proj1 Px)as SlotI;change(gas_cell x tx 16=Word(table_address item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(account_write_member_in_group x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q (in_or_app _ _ _ (or_intror Member))))as Qready.
pose proof(proj1(proj1 All item (in_or_app _ _ _ (or_intror InI))))as Iready.
pose proof(reusable_address_unique x h0 h0 q item (fresh_instance_is_reusable x h0 q Qready)
(fresh_instance_is_reusable x h0 item Iready) EqAddr)as ->.
exact(proj2 Present). }
destruct(catalog_indexed_vector_transfer start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M (declaration_base _ _ _ D) ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Operand)
as(top & more & rs & zs & V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8).
exists top,more,rs,zs;split;[exact V1|split;[exact V2|split;[exact V3|split;[exact V4|split;[exact V5|split;[exact V6|split;[exact V7|split;[exact V8|]]]]]]]].
intros a I;exact(vector_region_kept start en b u result bs pl rows n bo arr tx log buf h directory parts records zones f vs cmd ls rt v bo 88
M (declaration_base _ _ _ D) ToMerge Names Lookup B Under Run Gu Dir Snapshot ProtBo Operand a ltac:(unfold contained_word in *;lia)). }
destruct Change as(top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write & OutK).
split;[exact GroupResult|split;[exact(pinned_sources_frame u result tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Run)) Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _ (or_introl eq_refl));exact Cell|].
split.
2:{ intros a I;change(memory result a=memory en a);rewrite(OutK a I);exact(OutU a I). }
apply(scan_out_frame result (state_frame result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(catalog_address_floor_after_growth h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|split].
* exact(withdrawal_scan_regions_grow h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia) FitTx ltac:(lia) ltac:(lia) ltac:(lia) Regions).
* exact(catalog_protected_region_after_growth h parts records zones more rs zs bo 88 ProtBo ltac:(lia) Progress). }
pose proof(normal_frame_loop builder_incorporation_call b Q outer_guard account_scan_body Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm & Pins & _ & Value & (Sm0 & OutM)).
pose proof(scan_out_catalog (state_frame mid)bs pl rows n bo arr tx log buf cell directory floor Sm0)as Sm.
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:withdrawal_empty_outer mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0 (Exit Empty))as EqTail.
assert(Gt:active_block_transaction_tables tail bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(state_frame mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid))) Sm)as St.
assert(Et:withdrawal_empty_outer tail)by(change(withdrawal_empty_outer(state_frame tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(state_frame tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(catalog_direct_merge_prefix_out start tail z bs pl rows n bo arr tx log buf cell directory floor val
M (reached_trans _ _ _ _ _ _ ToMerge E) Gt St Low Before TailRun)as(m2 & _ & Eval2 & G2 & S2 & K2 & EI & KO).
pose proof(empty_outer_tail_frame m2 z val(EI Et)Eval2)as Ez.
split;[|split;[|split]].
- change(active_block_transaction_tables(state_frame fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(active_block_transaction_tables(state_frame z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(state_frame(state_frame fin)=state_frame z);rewrite Last;reflexivity.
- change(memory(state_frame fin)cell=memory en cell);rewrite Last.
change(memory(state_frame z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
- intros a I;change(memory(state_frame fin)a=memory en a);rewrite Last.
change(memory(state_frame z)a=memory en a);rewrite Ez;change(memory m2 a=memory en a);rewrite(KO a I).
change(memory(state_frame tail)a=memory en a);rewrite EqTail;exact(OutM a I).

Qed.
End Qz1fa8.

Module Qz1fa9.
Import Qz197.
Import Qza01.
Import Qz7ca Qz96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz257 Qzb Qz84f.
Import Parameters.
Import Qz9af Qz9b0 Qz15 Qzc7 Qz1e Qz11.
Import Qz1e3 Qz342 Qz9c9.
Import SourceSemantics.
Import Qz2ef Qz26.
Import lemmas.
Import Qz45f Qz12c Qz45e.
Import Qz2c1.
Import Qzd39.
Import Qzd71 Qza0.
Import Qzd02.
Import Qz819.
Import alignment.
Import Qza27.
Import extra.
Import option.
Import Qz150d Qzd77.
Import Qz1583.
Import asm.
Import list.
Import alist.
Import Qz9f8 Qzaff.
Import ffi.
Import Qz9ab.
Import Qzd14.
Import Qz17ec.
Import Qzd6e.
Import Qz14bb.
Import Qzd37.
Import Qz1532.
Import Qzd89.
Import Qzdf9.
Import Qz1f86.
Import Qz5cd.
Import Qz1f8a Qz1f92.
Import Qz1492.
Import Qz1493.
Import Qz14a4 Qz1f93.
Import Qz1f94.
Import Qz151a Qz13fa.
Import Qz157a Qz1f98 Qz1455.
Import Qz10d5 Qz1750.
Import Qz15ad.
Import Qz1710.
Import Qz1519 Qz1517.
Import Qz1f99.
Import Qz18d0.
Import Qz1f9b.
Import Qz1f9c Qz15af Qz1f9d.
Import Qz1fa2 Qz1fa8.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).

(* withdrawal_call_catalog_out with no merge premise left: [IDX] is discharged inside withdrawal_merge_output_idx. *)
Theorem withdrawal_call_catalog_observed input ctxt s0 k u v lower bo arr pl rows n bs cell nibu:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start withdrawal_stmt u ->evaluate(withdrawal_stmt,u)=(None,v) ->lower<=clock v ->
has_word u(strlit "pl")pl ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
FLOOKUP(globals u)nibble_key=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->
w2n sponge_frontier<=w2n pl ->w2n nibu+64<=w2n pl ->
prior_withdrawal_catalog u bo arr pl rows n bs(pl+n2w 48)%w ->prior_withdrawal_catalog u bo arr pl rows n bs(pl+n2w 56)%w ->
prior_withdrawal_catalog u bo arr pl rows n bs cell ->prior_withdrawal_catalog v bo arr pl rows n bs cell /\gas_cell v bo 64=gas_cell u bo 64 /\memory v cell=memory u cell.
Proof.
intros D start U P AtCall Whole Cut Pl CSp CellBs Nu NibC Spl NibPl C48 C56 CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
destruct(observed_block_allocation withdrawal_call_site withdrawal_stmt start u lower withdrawal_after_block_record M Base U P AtCall ltac:(pose proof(evaluate_clock _ _ _ _ Whole);lia))as(b0 & out & _ & Out & _ & CallSite).
pose proof Whole as Run0.
destruct(ordinary_call_exit _ _ _ _ _ Run0 Logic.I)as(vs & pc & ls & sh & rv & t & Args & Look & Run & _ & ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Pl;rewrite Pl in Args;injection Args as <-.
change(lower<=clock t)in Cut.
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(s:=st)in * end.
assert(AtBody:reached withdrawal_stmt u wb s).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=One);exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Whole)]]]. }
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(prior_withdrawal_catalog_frame u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).
assert(Pls:has_word s(strlit "pl")pl)by reflexivity.
destruct(returning_sequence Qz9ab.fresh_tx_call _ s t rv eq_refl Run)as(mid & New & Rest).
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|apply seq_left_run]).
assert(Cut0:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(fresh_passive_withdrawal_state start s mid lower bo arr idx M Base Fresh U P Cut0 New O)as(w & suffix & stop & W & Passive).
destruct(fresh_call_block_frame start s mid lower M Base Fresh U P Cut0 New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->gas_cell mid pl off=gas_cell s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:has_word mid(strlit "pl")pl)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ New);exact Pls).
assert(At:reached wb s (match wb with Seq _ q=>q|_=>panLang.Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
(* sk key address: installed at the initialized tail and kept up to the withdrawal body *)
assert(Key:w_buf w=block_key_address bs).
{ assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Init & _).
destruct withdrawal_key_checks as(BadW & Kw).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' & Bs' & Sk').
pose proof(path_code _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_ & _ & _ & _ & Kst & Tall & _).
destruct sys_cut_checks as(_ & Kt & Ball & _).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(reached_keeps_key _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs')))by(rewrite(proj2(reached_keeps_key _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(reached_trans _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(reached_keeps_key _ _ Tall _ _ _ _ (proj1 Mu) Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt & z & ReadN & A1 & E1 & ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm (eq_trans(Field 56 ltac:(lia))Nslot) ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr & y & ReadP & A2 & E2 & ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply bind_other;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot) ReadP)as -> end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i & x & [= <-] & A3 & E3 & ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(byte_flow_sound (While withdrawal_guard withdrawal_iteration) eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.
assert(BodyLoop:reached wb s (While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(tables_at_frame mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:has_word b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply bind_same|apply bind_other;[discriminate|]]).
assert(Rw:has_word b(strlit "wd")rows)by(unfold b;apply bind_other;[discriminate|apply bind_same]).
destruct(returning_sequence withdrawal_merge _ en x rv eq_refl Tail)as(fin & Merge & Done).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(withdrawal_block_before_output input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(reached_trans _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)nibble_key=Some(ValWord nibu))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) withdrawal_stmt u _ _ (proj1 Mu) ltac:(vm_compute;reflexivity) LocalLoop));exact Nu).
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P Cut0 New Src Bs InputIndex Dir Views HeapFloor (proj2 FloorRange) BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)
as(tx & log & Start & J0 & Align & ArrB & Fit & Group & Catalog).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof W as(h0 & aa & dd & ee & _ & _ & _ & _ & Jw & _ & _ & Tw & _).
rewrite Tw in Ts0;injection Ts0 as <-.
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(run_keeps_key _ _ Fixed (_,s)(path_code _ _ (proj1 M) _ _ Fresh)(eq_refl:keeps_key(strlit "journal") after_init_name Qz9ab.fresh_tx_call=true) _ _ New);exact J0).
rewrite Jw in J1;injection J1 as <-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:active_builder_index mid (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top & more & rs & zs & _ & _ & I & _).
exact(separated_builder_index_active mid (w_bs w) pl rows n bo arr (w_ts w) (w_log w) (BuilderKeyBuffer keybuf) keybuf more rs zs I). }
assert(Initial:withdrawal_complete_catalog b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(catalog_commit_at_frame bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LogEnd & OutEnd & ArrBeforeTx & _).
assert(LoopCut:lower<=clock en)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Complete:withdrawal_complete_catalog en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(withdrawal_loop_catalog bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia) Before Fit ltac:(lia) ltac:(lia)
input ctxt s0 k out rows (w2n n) lower D Out Order Rlow ltac:(now rewrite <-Eq) Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut). }
assert(MergeSite:reached wb s withdrawal_merge en)
by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(ReturnSite:reached wb s (panLang.Return(panLang.Const(n2w 0)))fin)
by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_right_run;exact Merge]).
pose proof(reached_trans _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
assert(TimeFin:lower<=clock fin)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Done);lia).
assert(We:withdrawal_complete_tables suffix stop en bo arr idx w).
{ apply(withdrawal_loop_complete suffix stop input ctxt s0 k out bo arr idx w rows (w2n n) lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend) Nlim U P b en 0 Here (conj Wb Passive) Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut). }
pose proof(proj2 We)as(_ & _ & _ & Source & _).
destruct(withdrawal_code_read_pins en w suffix stop Source)as(pins & Offsets & Pin).
assert(Nib0:FLOOKUP(globals en)nibble_key=Some(ValWord nibu))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) withdrawal_stmt u _ _ (proj1 Mu) ltac:(vm_compute;reflexivity) CallerMerge));exact Nu).
pose proof CSp as Front0;pose proof Before as Before0;pose proof NibC as Nlo.
pose proof Complete as((Wen & (Gen & _)) & Cen).
assert(MergeKey:FLOOKUP(globals en)builder_key=Some(ValWord keybuf))
by(rewrite(withdrawal_reached_builder_key s en _ (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out Site)) MergeSite);exact BufName).
pose proof Wen as(hpe & ae0 & de0 & ee0 & He & Ale & Hie & SkE & JE & CapE & BsE & TsE & LoE & BLE & LBE & BAE & ATE & SpE & _ & _ & _ & _ & _ & _ & OutE & _ & _ & _ & _ & _ & ApE & _).
assert(BoLo:88<=w2n bo)by lia.
assert(BoFl:w2n bo+88<=floor)by lia.
destruct(withdrawal_merge_output_idx input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nibu lower directory floor
D (reached_trans _ _ _ _ _ _ Out Site) MergeSite Wen MergeKey ArrB Align Fit Front0 Before0 Nib0 Nlo Offsets U P Merge TimeFin Gen Pin
(scan_out_of_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor Cen BoLo BoFl)
ltac:(lia) ltac:(lia))as(Gf & Cf & CellM & OutM).
assert(OutFm':forall a0,List.In a0[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory fin a0=memory en a0).
{ intros a0 [<-|[<-|[]]];apply OutM;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia. }
destruct(withdrawal_key_at_merge en bo arr idx w Wen(initialized_withdrawal_key_address input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite))
as(KeyId & KeyLow & KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)
by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
assert(Journal:journal_output_state en bo arr idx).
{ rewrite KeyId in SkE,LoE,BLE,ApE.
destruct(active_group_journal_read_layout en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf hpe Gen He SpE ApE)as(tab & Rd).
exists hpe,(block_key_address(w_bs w)),(w_log w),(w_bs w),tab.
exact(conj He(conj SkE(conj JE(conj CapE(conj LoE(conj BLE(conj LBE(conj BAE(conj OutE Rd))))))))). }
assert(Keys:forall key,List.In key[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals fin)key=FLOOKUP(globals en)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks key ltac:(cbn[List.In]in *;tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(run_keeps_key _ _ Closed (withdrawal_merge,en)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) MergeSite)) Good _ _ Merge). }
assert(BoKey:FLOOKUP(globals fin)(strlit "bo")=FLOOKUP(globals en)(strlit "bo")).
{ pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks(strlit "bo")ltac:(cbn[List.In];tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(run_keeps_key _ _ Closed (withdrawal_merge,en)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) MergeSite)) Good _ _ Merge). }
assert(OutF:output_fields fin bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Gf as(hpf & _ & _ & Hf & _ & Limf & _ & TxHf & _).
apply(output_fields_kept en fin bo arr idx OutE BoKey(proj1(evaluate_invariants _ _ _ _ Merge))OutFm').
exists hpf;split;[exact Hf|lia]. }
pose proof NibPl as NibU.
(* the payload cells across the merge: rerun the loop catalog and the merge theorem with the catalog for that cell *)
assert(CellKeep:forall c,prior_withdrawal_catalog u bo arr pl rows n bs c ->w2n sponge_frontier<=w2n c ->w2n c+8<=w2n bs ->w2n nibu+64<=w2n c ->
memory fin c=memory en c).
{ intros c Cc Sc Bc Nc.
pose proof(prior_withdrawal_catalog_frame u s bo arr pl rows n bs c Mu eq_refl Cc)as Cs.
destruct Cs as(_ & _ & Ix' & hp' & dir' & parts' & recs' & zones' & kb' & fl' & Dir' & Views' & HF' & FR' & BN' & SkE' & BR' & CR' & KR' & SR').
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp' dir' parts' recs' zones' kb' c fl'
M Base Fresh U P Cut0 New Src Bs Ix' Dir' Views' HF' (proj2 FR') BN' Bc SkE' BR' CR' KR' SR')
as(tx' & log' & _ & J0' & Al' & AB' & Fit' & Gr' & Cat').
pose proof Gr' as(h' & old' & fresh' & _ & _ & _ & _ & _ & _ & Ts0' & _).
rewrite Tw in Ts0';injection Ts0' as <-.
assert(J1':FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log'))by(rewrite(run_keeps_key _ _ Fixed (_,s)(path_code _ _ (proj1 M) _ _ Fresh)(eq_refl:keeps_key(strlit "journal") after_init_name Qz9ab.fresh_tx_call=true) _ _ New);exact J0').
rewrite Jw in J1';injection J1' as <-.
rewrite Eq in Gr',Cat',SkE'.
assert(Bc':w2n c+8<=w2n(w_bs w))by(rewrite<-Eq;exact Bc).
assert(MI':active_builder_index mid (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer kb')kb').
{ destruct Cat' as(top & more & rs & zs & _ & _ & I & _).
exact(separated_builder_index_active mid (w_bs w) pl rows n bo arr (w_ts w) (w_log w) (BuilderKeyBuffer kb') kb' more rs zs I). }
assert(In':withdrawal_complete_catalog b bo arr idx w pl rows n kb' c dir' fl').
{ apply(catalog_commit_at_frame bo arr idx w pl rows n kb' c dir' fl' mid b eq_refl).
exact(conj(conj W(conj Gr' MI'))Cat'). }
assert(Co':withdrawal_complete_catalog en bo arr idx w pl rows n kb' c dir' fl').
{ exact(withdrawal_loop_catalog bo arr idx w pl rows n kb' c dir' fl'
ltac:(lia) Bc' Fit' ltac:(lia) ltac:(lia)
input ctxt s0 k out rows (w2n n) lower D Out Order Rlow ltac:(now rewrite <-Eq) Nlim U P b en 0 Here
In' Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut). }
pose proof Co' as((Wen' & (Gen' & _)) & Cen').
assert(KB':FLOOKUP(globals en)builder_key=Some(ValWord kb'))
by(rewrite(withdrawal_reached_builder_key s en _ (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out Site)) MergeSite);exact BN').
destruct(withdrawal_merge_scan_catalog input ctxt s0 k s en fin w pl rows n bo arr idx kb' c pins nibu lower dir' fl'
D (reached_trans _ _ _ _ _ _ Out Site) MergeSite Wen' KB' AB' Al' Fit' Sc Bc' Nib0 Nc Offsets U P Merge TimeFin Gen' Pin Cen'
ltac:(lia) ltac:(lia))as(_ & _ & Mc).
exact Mc. }
assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply frame_slot_offset;pose proof(w2n_lt bs);lia).
assert(Off56:w2n(pl+n2w 56)%w=w2n pl+56)by(apply frame_slot_offset;pose proof(w2n_lt bs);lia).
assert(EarlyM:forall a,system_early_catalog_cells pl bo a ->memory fin a=memory en a).
{ intros a0 [<-|[<-|[<-|[<-|[]]]]].
- apply CellKeep;[exact C48|rewrite Off48;lia|rewrite Off48;lia|rewrite Off48;lia].
- apply CellKeep;[exact C56|rewrite Off56;lia|rewrite Off56;lia|rewrite Off56;lia].
- apply OutFm';cbn[List.In];tauto.
- apply OutFm';cbn[List.In];tauto. }
assert(LoopW:forall c,c<=56 ->memory en(pl+n2w c)%w=memory b(pl+n2w c)%w).
{ intros c Hc.
assert(Off:w2n(pl+n2w c)%w=w2n pl+c)by(apply frame_slot_offset;pose proof(w2n_lt bs);lia).
refine(withdrawal_loop_earlier_word input ctxt s0 k out bo arr idx w rows (w2n n) lower (pl+n2w c)%w nibu D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend) Nlim U P
ltac:(rewrite Off;lia) ltac:(rewrite Off,<-Eq;lia) ltac:(rewrite Off;rewrite KeyId in BLE;rewrite Eq in Plend;lia) ltac:(rewrite Off;lia)
b en 0 Here Wb Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut NibB). }
assert(BsKey:FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
{ destruct merge_bs_check as[Closed Good];exact(run_keeps_key _ _ Closed (withdrawal_merge,en)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) MergeSite)) Good _ _ Merge). }
assert(PayF:block_payload_words fin pl rows n(w_bs w)).
{ rewrite<-Eq;split;[rewrite BsKey,BsE,Eq;reflexivity|].
split;[exact Low|split;[exact Plend|split;[exact Rlow|split;[exact Rend|split]]]].
- unfold gas_cell;rewrite EarlyM by(unfold system_early_catalog_cells;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 48 ltac:(lia))Rslot).
- unfold gas_cell;rewrite EarlyM by(unfold system_early_catalog_cells;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 56 ltac:(lia))Nslot). }
pose proof(system_catalog_after_return en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor idx idx
Geo Journal ltac:(rewrite SkE,KeyId;reflexivity) BsE JE Keys OutF PayF Gf Cf)as Pfin.
rewrite<-Eq in Pfin.
pose proof(mapped_preserved _ _ _ _ Merge(mapped_preserved _ _ _ _ Loop(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Here))))as Mfin.
pose proof(prior_withdrawal_catalog_frame fin x bo arr pl rows n bs cell Mfin(direct_return_frame _ _ _ _ Done)Pfin)as Px.
split;[apply(prior_withdrawal_catalog_frame x _ bo arr pl rows n bs cell(mapped_preserved _ _ _ _ Done Mfin));[reflexivity|exact Px]|].
split.
2:{ change(memory(state_frame x)cell=memory u cell);rewrite(direct_return_frame _ _ _ _ Done).
change(memory fin cell=memory u cell);rewrite CellM.
assert(LoopCell:memory en cell=memory b cell).
{ apply(withdrawal_loop_earlier_word input ctxt s0 k out bo arr idx w rows (w2n n) lower cell nibu D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend) Nlim U P CSp ltac:(now rewrite <-Eq) ltac:(rewrite KeyId in BLE;lia) NibC
b en 0 Here Wb Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop LoopCut NibB). }
rewrite LoopCell;change(memory mid cell=memory s cell);apply Older;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate)|assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia)];lia. }
(* the output index word bo+64 is the call's original idx *)
assert(GE:gas_cell en bo 64=Word idx).
{ destruct OutE as(_ & _ & _ & Fs);exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(GU:gas_cell u bo 64=Word idx).
{ pose proof O as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fs) & _).
exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(C64:contained_word bo 72(bo+n2w 64)%w)
by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
unfold gas_cell in GE,GU|-*.
change(memory(state_frame x)(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(direct_return_frame _ _ _ _ Done);change(memory fin(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(OutM _ C64),GE,GU;reflexivity.
Qed.
End Qz1fa9.

Module Qz1faa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1dd Qz1e3 Qz7ca Qzd37 Qz150d Qz1767 Qz1f7d Qz1fa9 Qz45e Qz9f8 Qz3c6 Qz1d0 Qzb Qz1e Qzf Qzd Qz26.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem withdrawal_assertion_frame input ctxt s0 k u v lower bo arr pl rows n bs pivot nib assertion:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start withdrawal_stmt u ->evaluate(withdrawal_stmt,u)=(None,v) ->lower<=clock v ->
has_word u(strlit "pl")pl ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->
w2n sponge_frontier<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->
prior_withdrawal_catalog u bo arr pl rows n bs pivot ->
(forall cell,cells assertion cell ->w2n pl<=w2n cell) ->owned_below assertion bs ->
holds assertion(memory u) ->holds assertion(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Floor Limit H.
pose proof Cat as((_ & _ & PlBs & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _).
pose proof(payload_catalog_slots u bo arr pl rows n bs pivot ltac:(lia) Cat)as Slots.
apply(holds_local assertion (memory u) (memory v));[|exact H].
intros cell C;specialize(Floor cell C);specialize(Limit cell C).
assert(Word:prior_withdrawal_catalog u bo arr pl rows n bs cell).
{ apply(prior_catalog_at_earlier_word u bo arr pl rows n bs pivot cell Cat);
[assert(104<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia]. }
exact(proj2(proj2(withdrawal_call_catalog_observed input ctxt s0 k u v lower bo arr pl rows n bs cell nib
D U P At Run Cut Pl ltac:(lia) Limit Nib ltac:(lia) Sponge Before
(Slots _ (or_intror(or_introl eq_refl))) (Slots _ (or_intror(or_intror eq_refl))) Word))).
Qed.

Import Qz108c Qz108b Qz96 Qz6a7.
Theorem withdrawal_descriptor_frame input ctxt s0 k u v lower bo arr pl rows n bs pivot nib descriptors mark count:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start withdrawal_stmt u ->evaluate(withdrawal_stmt,u)=(None,v) ->lower<=clock v ->
has_word u(strlit "pl")pl ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->
w2n sponge_frontier<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->
prior_withdrawal_catalog u bo arr pl rows n bs pivot ->
(forall cell,cells(descriptor_prefix_assertion descriptors mark count)cell ->memory v cell=memory u cell) ->
holds(execution_withdrawal_frame pl descriptors mark count)(memory u) ->
holds(execution_withdrawal_frame pl descriptors mark count)(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Rows (Apart & Count & Values).
split;[exact Apart|split].
- apply(withdrawal_assertion_frame input ctxt s0 k u v lower bo arr pl rows n bs pivot nib _
D U P At Run Cut Pl Nib Sponge Before End Cat);[| |exact Count].
all: intros a Eq;change(a=(pl+n2w 56)%w)in Eq;subst a;
pose proof Cat as((_ & _ & PlBs & _) & _);
rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
- exact(holds_local (descriptor_prefix_assertion descriptors mark count) (memory u) (memory v) Rows Values).
Qed.
End Qz1faa.

Module Qz1fab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzd02 Qz9af Qz9b0 Qzcac Qz342 Qz257 Qz15 Qz1e3 Qz1d0 Qz1dd Qzf Qzd.
Import Qz8a6 Qzd2d Qzeba Qz9f8 Qzaff Qzd01 Qzebb Qz8a5.
Theorem withdrawal_nibble_bindings input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_withdrawals)sys ->
reached (function_body guestFn_process_withdrawals)sys p u ->exists nib,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib).
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Safe & _).
assert(Bad:before_cut tail_marker system_packet_site safe_before_init(function_body guestFn_process_withdrawals)=false)by(vm_compute;reflexivity).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & nib & B & P & Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists nib;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|].
exact(eq_trans(eq_sym(initialized_attempt_nibble_origin input ctxt s0 k st D Visit))P).
Qed.
End Qz1fab.

Module Qz1fac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qz15 Qz45f Qz1e3 Qz1d0 Qz1dd Qz1029 Qz3c6 Qz30f Qzcf0 Qz1e2 Qzf Qz7ca Qzd37 Qz137 Qz125c Qz1708 Qz1faa Qz108c Qz108b Qz150d Qz1767 Qz45e Qz9f8 Qz2ef Qz1e Qzd Qz1038 Qz16f2 Qzb Qz30c Qz184e Qz1fab Qz10bb Qz1847.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Lemma lexical_withdrawal_site {F}(b s:state 64 F)site args:
lreach beacon_call_site b site s ->calls_here site(strlit "process_withdrawals")args ->site=withdrawal_stmt.
Proof.
intros Path Call.
assert(Sites:List.filter(is_call_to(strlit "process_withdrawals"))(subs beacon_call_site)=[withdrawal_stmt])by(vm_compute;reflexivity).
assert(In:List.In site(List.filter(is_call_to(strlit "process_withdrawals"))(subs beacon_call_site))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|].
destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity. }
rewrite Sites in In;destruct In as[<-|[]];reflexivity.
Qed.
Lemma withdrawal_returns_zero {F}(s t:state 64 F) ret:
evaluate(function_body guestFn_process_withdrawals,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0).
Proof.
apply(all_returns_sound (fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun v=>v=ValWord(n2w 0))).
- intros e Check u v E;destruct e;try discriminate Check;apply bool_decide_spec in Check;subst;injection E;auto.
- vm_compute;reflexivity.
Qed.
Lemma withdrawal_body_call {F}(s t:state 64 F)args p ls rt rv:
code s=guest_table ->calls_here withdrawal_stmt(strlit "process_withdrawals")args ->
Qz1d0.entry_call s(strlit "process_withdrawals")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
evaluate(withdrawal_stmt,s)=(None,set_locals(locals s)t).
Proof.
intros C [_ Args] (vs & A & L & T) E.
change([Var Local(strlit "pl")]=args)in Args;subst args.
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(function_body guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof L as S;unfold lookup_code in S;rewrite C,Fn in S;destruct(_ && _)%bool in S;[injection S as <- _ <-|discriminate S].
pose proof(withdrawal_returns_zero _ _ _ E)as ->.
unfold withdrawal_stmt;rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L.
apply N.eqb_neq in T;rewrite T,fix_clock_evaluate,E,bd_true by reflexivity;reflexivity.
Qed.
Theorem lexical_withdrawal_descriptor input ctxt s0 k b site u args p ls rt ret v lower bo arr pl rows n bs pivot descriptors mark count:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lreach beacon_call_site b site u ->
calls_here site(strlit "process_withdrawals")args ->Qz1d0.entry_call u(strlit "process_withdrawals")args p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->lower<=clock v ->
has_word b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
prior_withdrawal_catalog u bo arr pl rows n bs pivot ->
(forall a,cells(descriptor_prefix_assertion descriptors mark count)a ->memory v a=memory u a) ->
holds(execution_withdrawal_frame pl descriptors mark count)(memory u) ->
holds(execution_withdrawal_frame pl descriptors mark count)(memory v).
Proof.
intros D start U P At Path Here Entry Run Cut Pb Bs Bo Prior Writes Before.
assert(Pl:has_word u(strlit "pl")pl).
{ unfold has_word in *;rewrite(lreach_lkeep (strlit "pl") beacon_call_site b site u ltac:(vm_compute;reflexivity) Path);exact Pb. }
pose proof(lexical_withdrawal_site b u site args Path Here)as ->.
pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ Path))as Visit.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Visit)as C.
assert(BTime:lower<=clock b).
{ pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ Path)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock v<=clock u-1)in Le;lia. }
destruct(initialized_beacon_spans input ctxt s0 k b lower D U P BTime At)
as(pl0 & bs0 & bo0 & count0 & Bs0 & Order & Floor & Pl0 & _ & _ & _ & Bo0 & End & _).
unfold has_word in Pl0,Pb;rewrite Pb in Pl0;injection Pl0 as <-.
rewrite Bs in Bs0;injection Bs0 as <-;rewrite Bo in Bo0;injection Bo0 as <-.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inner.
pose proof Entry as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(function_body guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock u))in Inner.
destruct(withdrawal_nibble_bindings input ctxt s0 k en _ en D Inner (reached_root _ _))as(nib & Nu & Ns).
pose proof(Order nib Ns)as NibEnd.
exact(withdrawal_descriptor_frame input ctxt s0 k u (set_locals(locals u)v) lower bo arr pl rows n bs pivot nib descriptors mark count
D U P Visit (withdrawal_body_call u v args _ ls rt ret C Here Entry Run) Cut Pl Nu Floor NibEnd End Prior Writes Before).
Qed.

Import Qz12f2.
Theorem lexical_withdrawal_calls input ctxt s0 k b bo bs pl descriptors mark count allow:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
reached Qz15.entry_call start beacon_call_site b ->
has_word b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
(forall u args p ls rt ret v, lreach beacon_call_site b withdrawal_stmt u ->
calls_here withdrawal_stmt(strlit "process_withdrawals")args ->
Qz1d0.entry_call u(strlit "process_withdrawals")args p ls rt ->
evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->
exists arr rows n pivot,prior_withdrawal_catalog u bo arr pl rows n bs pivot /\
(forall a,cells(descriptor_prefix_assertion descriptors mark count)a ->memory v a=memory u a)) ->
let P:=fun u=>holds(execution_withdrawal_frame pl descriptors mark count)(memory u) in
lexical_frame_calls beacon_call_site b P (fun f=>allow f && negb(bool_decide(f=strlit "process_withdrawals"))) ->
lexical_frame_calls beacon_call_site b P allow.
Proof.
intros D start U P At Pl Bs Bo Rows Inv Others site u f args p ls rt Path Here Allowed Entry v ret Run Held.
destruct(bool_decide(f=strlit "process_withdrawals"))eqn:Kind.
- apply bool_decide_spec in Kind;subst f.
pose proof(lexical_withdrawal_site b u site args Path Here)as ->.
destruct(Rows _ _ _ _ _ _ _ Path Here Entry Run)as(arr & rows & n & pivot & Prior & Words).
exact(lexical_withdrawal_descriptor input ctxt s0 k b withdrawal_stmt u args p ls rt ret v 0 bo arr pl rows n bs pivot descriptors mark count
D U P At Path Here Entry Run (N.le_0_l _) Pl Bs Bo Prior Words Held).
- refine(Others site u f args p ls rt Path Here _ Entry v ret Run Held).
cbn beta. now rewrite Allowed,Kind.
Qed.
End Qz1fac.

Module Qz1fad.
Import Qz1029.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz30f Qz310 Qz248 Qz208 Qzc90 Qz33f Qz1d5.
Import Qz2c1 Qzc97 Qz351 Qzc93.
Import Qzc99 Qz1073 Qz107c Qz1077 Qz1075 Qz15 Qz87e Qzb67 Qzba4 Qza02 Qz432 Qz45e Qz1a0 Qz1dd Qz9f9 Qza15 Qz1e3 Qz26 Qz45f Qz3b0 Qzb31 Qz1072 Qz3ce Qz1066.
Import SourceSemantics.
Import Qz107b Qz1082 Qz1083 Qz1084 Qz1085.
Import Qz1086 Qz108c Qz10ea Qz257 Qzc81 Qz1d1.
Import Qza01.
Import Qzd6e Qzd55 Qzd6c Qz351 Qz50a Qz24e Qz2e3 Qza1 Qz34e Qz1065 Qz107a Qz9c9 Qza2 Qz342 Qz11.
Lemma header_journal_before_heap input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start header_binding h ->
exists log hp,FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) /\heap_ptr_at h hp /\
w2n log+journal_bytes<=w2n hp<=w2n heap_limit.
Proof.
intros D start Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct header_scan_checked as(U & Check & Read).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Site)as(st & Origin & Route).
pose proof(path_code _ _ (proj1 M) _ _ Origin)as C.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D) Origin)
as(buf & log & hp & (Sk & J & Cap & H) & _ & Fit).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Check C Route))as(t & Run & Mg).
pose proof(read_only_sound _ (@no_reads_sound _) _ Read _ _ _ C Run)as Same.
assert(G:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
exists log,hp;unfold heap_ptr_at;rewrite G;auto.
Qed.

Theorem returned_descriptor_journal input ctxt s0 k en fin ret rows descriptors:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start payload_header_body en ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
reached payload_header_body en withdrawal_builder_tail rows ->
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord descriptors) ->
exists log,FLOOKUP(globals fin)(strlit "journal")=Some(ValWord log) /\w2n log+journal_bytes<=w2n descriptors.
Proof.
intros D start At Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq);subst en.
destruct(header_journal_before_heap input ctxt s0 k h D To)as(log & hp & J & H & Fit).
destruct(late_digest_before_withdrawals true _ fin rows hp ret (path_mapped _ _ _ _ M At) H (proj2 Fit) Run Hit)
as(dst & arr & R & W & Hd & Up & _);change(FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr))in W.
rewrite Array in W;injection W as <-.
exists log;split;[|lia].
rewrite(run_keeps_key _ _ (proj2(proj1 journal_globals_fixed))(payload_header_body,_) (path_code _ _ (proj1 M) _ _ At) eq_refl _ _ Run);exact J.
Qed.

Theorem builder_withdrawal_journal input ctxt s0 k block site caller descriptors:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz15.entry_call start block_body block ->
lreach block_body block site caller ->FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord descriptors) ->
exists log,w2n log+journal_bytes<=w2n descriptors /\
forall p s,reached block_body block p s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Sites At Path Published.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_execute_edge start block M At)as(before & A & Edge).
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & _).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
pose proof(reached_child _ _ _ _ _ _ To Edge)as Visit.
destruct(returned_header_count_and_descriptors input ctxt s0 k en fin ret D Sites En Whole)
as(rows & arr & n & hdr & mark & Hit & Addr & _).
pose proof(execution_uses_published_pointer en rows caller h fin ret site (path_code _ _ (proj1 M) _ _ En)
Hit Whole (reached_trans _ _ _ _ _ _ Visit (lreach_reached _ _ _ _ Path)))as Same.
rewrite Same,Addr in Published;injection Published as <-.
destruct(returned_descriptor_journal input ctxt s0 k en fin ret rows arr D En Whole Hit Addr)as(log & Log & Bound).
exists log;split;[exact Bound|];intros p s Step.
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) constructor_tail resumed p s
(path_code _ _ (proj1 M) _ _ Resume) eq_refl (reached_trans _ _ _ _ _ _ Visit Step))).
exact Log.
Qed.
End Qz1fad.

Module Qz1fae.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz1a0 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
(* The block record and witness precede the output record. Either table can
   grow later, so its live segments are protected individually. *)
Definition replay_row_word (row:table_instance)(a:word 64):Prop :=
exists b n,instance_segments row b n /\contained_word b n a.
End Qz1fae.

Module Qz1faf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz1a0 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Definition replay_control_word (ws:word 64) (hi:N) (bs a:word 64):Prop :=
a=ws \/ (hi<=w2n a /\w2n a+8<=w2n ws) \/ a=(bs+n2w 32)%w \/ a=(bs+n2w 72)%w.

Theorem replay_layout_updated_rows {F}(start s t:state 64 F) old next ws lo hi bs storage after index:
heap_ptr_at t next ->w2n old<=w2n next<=w2n heap_limit ->
block_before_output start s old ws lo hi bs storage ->block_slot_order s ->
table_address after=table_address storage ->reusable_instance_ready t next after ->table_bytes after=20 ->
leaf_table_slot s bs 72(table_address index) ->truncate_row t next index ->table_bytes index=20 ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,replay_control_word ws hi bs a ->memory t a=memory s a) ->
ordered_live_replay_block start t.
Proof.
intros Hp (Grow & Max) Layout Order Addr Ready Size IndexSlot Index Width D Byte W B Keep.
destruct Layout as(_ & Floor & Room & Hi & Fit & Ws & Registry & Bs & BsFit & _ & S & _ & _ & Low).
assert(Equal:forall off,off=32 \/off=72 ->memory t(bs+n2w off)%w=memory s(bs+n2w off)%w).
{ intros off [->| ->];apply Keep;unfold replay_control_word;auto. }
assert(Field:forall off tab,off=32 \/off=72 ->leaf_table_slot s bs off tab ->leaf_table_slot t bs off tab).
{ intros off tab O (Dom & V);split;[now rewrite D|unfold gas_cell;now rewrite Equal]. }
split.
- exists next,ws,lo,hi,bs,after;split;[exact Hp|]. unfold block_before_output.
split;[exact Max|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[lia|]]]]].
split;[now rewrite W|split;[apply(registered_witness_layout_frame start s t ws lo hi Registry D Byte);[apply Keep;left;reflexivity|intros a L U;apply Keep;right;left;auto]|]].
split;[now rewrite B|split;[lia|split]].
+ exists next,index;exact(conj Hp(conj(Field 72 _ (or_intror eq_refl)IndexSlot)(conj Index Width))).
+ split;[rewrite Addr;exact(Field 32 _ (or_introl eq_refl)S)|split;[exact Ready|split;[exact Size|now rewrite Addr]]].
- apply(slot_order_transfer s t W B);[|exact Order].
intros base off tab K Off(Dom & V);rewrite Bs in K;injection K as <-.
split;[now rewrite <-D|unfold gas_cell in *;rewrite Equal in V by exact Off;exact V].
Qed.
Theorem replay_layout_framed_rows {F}(start s t:state 64 F) old next ws lo hi bs storage index:
heap_ptr_at t next ->w2n old<=w2n next<=w2n heap_limit ->
block_before_output start s old ws lo hi bs storage ->block_slot_order s ->
leaf_table_slot s bs 72(table_address index) ->truncate_row s old index ->table_bytes index=20 ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,replay_control_word ws hi bs a \/replay_row_word storage a \/replay_row_word index a ->memory t a=memory s a) ->
ordered_live_replay_block start t.
Proof.
intros Hp Range Layout Order Slot Index Width D Byte W B Keep.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ready & Size & _).
apply(replay_layout_updated_rows start s t old next ws lo hi bs storage storage index Hp Range Layout Order eq_refl);try assumption.
- destruct Ready as(Base & Wd & Wide & Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(reusable_contents_frame s t old next _ _ _ (table_lanes storage)_ Content (proj1 Range) Wd eq_refl D Byte).
intros b n a Seg Cell;apply Keep;right;left;exists b,n;auto.
- apply(widen_truncate_row t old next index(proj1 Range));apply(truncate_row_segments s t old index Index D Byte).
intros b n a Seg Cell;apply Keep;right;right;exists b,n;auto.
- intros;apply Keep;auto.
Qed.
End Qz1faf.

Module Qz1fb0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Definition owned_replay_storage {F}(s:state 64 F)hp bs:=exists x,leaf_table_slot s bs 32(table_address x) /\table_bytes x=20 /\reusable_instance_ready s hp x.
Lemma block_storage_from_instances {F}(s:state 64 F)hp bs old:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
(forall x,List.In x old ->reusable_instance_ready s hp x) ->owned_replay_storage s hp bs.
Proof.
intros R Items.
assert(Pick:forall kinds xs,List.Forall2(represents_block_row s bs)kinds xs ->List.In(Build_record_table 32 20 24 32)kinds ->
exists x,List.In x xs /\leaf_table_slot s bs 32(table_address x) /\table_bytes x=20).
{ intros kinds xs Rep;induction Rep as[|r x rs ys Rep Rest IH];[contradiction|].
intros[Eq|In];[subst r;exists x;split;[now left|exact(conj(proj1 Rep)(proj1(proj2 Rep)))]|].
destruct(IH In)as(z & Zin & Row);exists z;split;[now right|exact Row]. }
destruct(Pick _ _ R ltac:(cbn[block_rows List.app List.In];tauto))as(x & In & Slot & Width).
exists x;exact(conj Slot(conj Width(Items _ In))).
Qed.


Theorem active_replay_storage {F}(t:state 64 F)next bs pl rows n bo arr tx log builder:
heap_ptr_at t next ->active_block_transaction_tables t bs pl rows n bo arr tx log builder ->owned_replay_storage t next bs.
Proof.
intros Hp (hp & oldrows & fresh & Ptr & Al & Lim & BsRange & TxRange & Bs & Tx & Reps & _ & _ & Group & _).
unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
apply(block_storage_from_instances t next bs oldrows Reps);intros x H.
destruct(seed_runtime_group t next _ _ Group)as(Items & _);exact(proj1(Items x ltac:(apply in_or_app;now left))).
Qed.
Theorem replay_after_owned_tables {F}(start s t:state 64 F) old next ws lo hi bs storage:
heap_ptr_at t next ->w2n old<=w2n next<=w2n heap_limit ->
block_before_output start s old ws lo hi bs storage ->block_slot_order s ->
owned_replay_storage t next bs ->
linked_block_index t bs ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,replay_control_word ws hi bs a ->memory t a=memory s a) ->
ordered_live_replay_block start t.
Proof.
intros Hp Grow Layout Order (x & Slot & Width & Ready) (ht & index & Ht & Idx & Link & IdxSize) D Byte W B Keep.
unfold heap_ptr_at in Hp,Ht;rewrite Hp in Ht;injection Ht as <-.
assert(Back:forall off tab,(off=32 \/off=72) ->leaf_table_slot t bs off tab ->leaf_table_slot s bs off tab).
{ intros off tab O(Dom & V);split;[now rewrite <-D|unfold gas_cell in *;rewrite Keep in V;[exact V|unfold replay_control_word;destruct O as[->| ->];auto]]. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Field) & _).
destruct(Back 32 _ (or_introl eq_refl)Slot)as(_ & New);rewrite Field in New;injection New as Eq.
exact(replay_layout_updated_rows start s t old next ws lo hi bs storage x index Hp Grow Layout Order (eq_sym Eq)Ready Width (Back 72 _ (or_intror eq_refl)Idx) Link IdxSize D Byte W B Keep).
Qed.
End Qz1fb0.

Module Qz1fb1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qze0e Qza01 Qzd5 Qza07.
Theorem active_scratch_region_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder (buf:word 64) (size:N):
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx buf 64 ->size<=64 -> active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf)size ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Scratch Size (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Low Gl D Byte W ((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & _ & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(OldMember:forall spec peer,List.In spec(block_rows++[account_index_table]) ->
leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->List.In peer old).
{ intros spec peer I (_ & S) P;destruct(row_binding_member s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(seed_runtime_group s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(reusable_address_unique s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember account_index_table index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Next:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
apply(replay_layout_framed_rows start s t hp hp ws lo hi bs storage index Next ltac:(lia) Layout Order Ix Link IdxSize D Byte);try now rewrite Gl.
intros addr [Control|Rows].
- apply W;left;destruct Control as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Away:forall item,List.In item old ->replay_row_word item addr ->memory t addr=memory s addr).
{ intros item In (b & len & Seg & C);assert(All:List.In item(old++fresh))by(apply in_or_app;auto).
pose proof(proj2(proj1 Group item All)buf 64 b len Scratch Seg)as Apart.
unfold segment_apart in Apart;unfold contained_word in C;apply W;lia. }
destruct Rows as[StWord|IxWord];[exact(Away storage StIn StWord)|exact(Away index IxIn IxWord)].
Qed.
End Qz1fb1.

Module Qz1fb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd77.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Import Qz14b5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzdfc Qzd75.
Import Qz144b Qz13f7 ProtectedGlobal Qzc0 Qz14af Qz1455 Qz3c6.
Import Qz1fb1 Qz1308.
Theorem index_key_piece_replay {F}(start s t:state 64 F)p buf bs pl rows n bo arr tx log:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
evaluate(p,s)=(None,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Piece M K Low Hi Group Run.
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K ltac:(pose proof(w2n_lt tx);lia) Run)as(_ & Around).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(active_scratch_region_replay start s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf 64);try assumption;try lia.
- left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia].
- apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity.
Qed.
End Qz1fb2.

Module Qz1fb3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Theorem tx_set_preserves_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->
gas_cell s tx(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros owns (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Member Slot M T K V Fit Query Run ((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & _ & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(OldMember:forall spec peer,List.In spec(block_rows++[account_index_table]) ->
leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->List.In peer old).
{ intros spec peer I (_ & S) P;destruct(row_binding_member s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(seed_runtime_group s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(reusable_address_unique s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember account_index_table index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
destruct(row_binding_member s tx _ _ row Tx Member)as(pre & item & post & -> & ((_ & Field) & Size & _)).
rewrite Slot in Field;injection Field as Addr.
rewrite app_assoc in Group,Unique.
destruct(set_group_member s t hp owns (old++pre) item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M ltac:(rewrite <-Addr;exact T) K V Run)as(stop & a & P & Align & Span & Kept & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(replay_layout_framed_rows start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize D Byte).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
- intros addr [Control|Rows].
+ apply(Keep (n2w 88)(w2n bs+80-88)addr);[left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor.
destruct Control as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct Rows as[(b & len & S & C)|(b & len & S & C)];apply(Keep b len addr);try exact C;right;
[exists storage|exists index];split;try exact S;apply in_or_app;left;apply in_or_app;now left.
Qed.
End Qz1fb3.

Module Qz1fb4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qz9a8 Qz1fb3.
Theorem tx_mark_keeps_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->mapped s ->
96<=w2n key ->w2n key+20<=w2n bs ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp & old & fresh & Ptr & Al & Lim & Room & _ & _ & Ts & _ & Tx & _).
set(spec:=Build_record_table 8 20 24 32).
assert(Member:List.In spec tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) key(proj1 M)Ts Slot Arg Run)as(en & fin & ret & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Se:gas_cell en tx(record_offset spec)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset spec)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Bound:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
apply(ordered_replay_frame start fin t Exit).
exact(tx_set_preserves_replay start en fin bs pl rows n bo arr tx log builder spec (table_address item)key(n2w 1)ret Ge Member Se Me T K V ltac:(change(w2n key+20<=dimword 64);lia)
(preblock_query_covered bs pl rows n log bo arr builder tx key 20 Low High Bound)Body(ordered_replay_frame start s en Entry Own)).
Qed.
End Qz1fb4.

Module Qz1fb5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf8b Qze6d Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem index_setter_from_post_storage {F}(start s t:state 64 F)bs hp item key value ret:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall stop,heap_ptr_at t stop ->owned_replay_storage t stop bs) ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address item) ->truncate_row s hp item ->table_bytes item=20 ->
supported_set_key(table_address item)(array_order(table_arrays_at item))(array_capacity(table_arrays_at item))key hp(table_bytes item) ->
mapped s ->has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->
ordered_live_replay_block start t.
Proof.
intros Bs Al Lim Storage H Slot R Size Rel M T K V Run ((old & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & BsFit & _ & St & _).
rewrite Bs in B;injection B as <-.
unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _ & Above);specialize(Above _ Slot).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Ptr & _ & Grow).
assert(After:exists target,table_address target=table_address item /\table_bytes target=table_bytes item /\truncate_row t stop target).
{ destruct(public_set_supported_key s t hp item key (Word value) ret R H Al Lim Rel M T K V Run)as[Same|(ns & ord & ht & Ht & _ & Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(widen_truncate_row t hp stop item(proj1 Grow)Same)]].
- unfold heap_ptr_at in Ht,Ptr;rewrite Ptr in Ht;injection Ht as <-.
lazymatch type of Moved with truncate_row _ _ ?r => exists r;exact(conj eq_refl(conj eq_refl Moved)) end. }
destruct After as(target & Addr & Width & Done).
pose proof(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & End & pos & idx & live & slots & Lay & _).
destruct(supported_query_separation s _ hp _ _ _ pos _ key _ _ Lay End Al Lim Rel)as(Sep & Fit).
pose proof(public_separated_key_frame s t hp item key value ret R H Lim Sep Fit M T K V Run)as Cells.
assert(Control:forall a,replay_control_word ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Cells (n2w 88)(w2n bs+80-88)a).
- right;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor;lia.
- destruct Lay as((NL & NE & _) & KL & KE & _);unfold table_outside_segment,segment_apart;change(w2n(n2w 88:word 64))with 88;repeat split;left;lia.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor.
destruct A as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Linked:linked_block_index t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom & S);split;[now rewrite D|unfold gas_cell;rewrite Control;[exact S|unfold replay_control_word;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(replay_after_owned_tables start s t hp stop ws lo hi bs storage Ptr Grow Layout Order (Storage stop Ptr) Linked D Byte);[| |exact Control].
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End Qz1fb5.

Module Qz1fb6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qze0f Qz9a9 Qz1fb5 Qzd8d Qzf26.
Local Abbreviation mark := (function_body guestFn_record_pre_state_read).
Theorem withdrawal_mark_keeps_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->mapped s ->
96<=w2n key ->w2n key+20<=w2n bs ->has_word s(strlit "addr")key ->
evaluate(mark,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp & _ & _ & H & Al & Lim & _ & _ & Bs & _).
pose proof Own as((h & ws & lo & hi & base & storage & _ & _ & _ & _ & _ & _ & Ws & _ & B & _ & (top & item & Ptr & Slot & Row & Size) & St & _) & Order).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Order _ _ _ Ws Bs St)as(_ & _ & Before);specialize(Before _ Slot).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & k & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Arg;rewrite Arg in Input;injection Input as <-.
destruct(mark_active_block_read s t bs pl rows n bo arr tx log builder key ret M Active Low High Arg Run)as(After & _).
apply(ordered_replay_frame start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Se:leaf_table_slot en bs 72(table_address item))by(change(leaf_table_slot(state_frame en)bs 72(table_address item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
apply(index_setter_from_post_storage start en fin bs hp item key (n2w 1) rv Bg Al Lim);try assumption.
- intros stop P;apply(active_replay_storage fin stop bs pl rows n bo arr tx log builder P).
change(active_block_transaction_tables(state_frame fin)bs pl rows n bo arr tx log builder);rewrite <-Exit;exact After.
- exact(truncate_row_frame s en hp item Entry Row).
- left;left;rewrite Size;lia.
- exact(ordered_replay_frame start s en Entry Own).
Qed.
End Qz1fb6.

Module Qz1fb7.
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

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz1bd Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz12c.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c Qz525 Qz81f.


Import Qz9a7 Qz822.
Import Qz9a8 Qz2c1.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz9aa Qz829 Qz82b.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qz9a9 Qz1e2.
Definition block_lookup_tail:=after_account_mark pre.
Definition after_block_read:=match block_lookup_tail with DecCall _ _ _ _ (Seq _ (Seq _ tail))=>tail|_=>Skip end.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qz9cc Qzafc.
Local Abbreviation opttail:=(after_account_mark(function_body guestFn_get_account_optional)).
End Qz1fb7.

Module Qz1fb8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qz9a8 Qz1fb3.
Import Qza14 Qze75 Qze0f Qz1fb4 Qz1fb6 Qzd0f Qzdfa Qz9cc Qz1fb7 Qz2c1 Qz1dd Qz1d0 Qz11.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Theorem withdrawal_optional_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder addr rv:
let group:=fun u=>active_block_transaction_tables u bs pl rows n bo arr tx log builder in
mapped s ->group s ->96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall before last v,reached opt s after_block_read before ->has_word before(strlit "addr")addr ->
group before ->ordered_live_replay_block start before ->evaluate(after_block_read,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->ordered_live_replay_block start last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros group M Active Lo Hi A Witness Run Own.
assert(GroupFrame:forall u z,state_frame z=state_frame u ->group u ->group z).
{ intros u z E G;change(group(state_frame z));rewrite E;exact G. }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(proj1(mark_active_address s u bs pl rows n bo arr tx log builder addr M Active Lo Hi A Mark))as U.
pose proof(tx_mark_keeps_replay start s u bs pl rows n bo arr tx log builder addr Active M Lo Hi A Mark Own)as Ru.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(ordered_replay_frame start u t Frame Ru).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(GroupFrame u m Frame U)as Gm.
pose proof(proj1(mark_active_address m z bs pl rows n bo arr tx log builder addr Mm Gm Lo Hi Key Again))as Gz.
pose proof(tx_mark_keeps_replay start m z bs pl rows n bo arr tx log builder addr Gm Mm Lo Hi Key Again (ordered_replay_frame start u m Frame Ru))as Rz.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(ordered_replay_frame start z t (eq_trans Final Same)Rz).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(GroupFrame z en Entry Gz)as Ge.
pose proof(proj1(mark_active_block_read en f bs pl rows n bo arr tx log builder addr r Me Ge Lo Hi Ae Record))as Gf.
pose proof(withdrawal_mark_keeps_replay start en f bs pl rows n bo arr tx log builder addr r Ge Me Lo Hi Ae Record (ordered_replay_frame start z en Entry Rz))as Rf.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(ordered_replay_frame start last t(eq_trans Final Last)(Witness before last v Visit Ab(GroupFrame f before Exit Gf)(ordered_replay_frame start f before Exit Rf)End Time)).
Qed.
End Qz1fb8.

Module Qz1fb9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import SourceSemantics.
Import Qzc8c Qz15 Qz1d0 Qz1dd Qz1e3 Qzd2e Qzd22 Qz9cc Qzdff Qz12fb Qz9ab Qz8a6 Qz9f8 Qz26 Qz7ca.
Lemma replay_row_bounds {F}(s:state 64 F)hp row a:
reusable_instance_ready s hp row ->replay_row_word row a ->
w2n(table_address row)<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(Base & Width & Wide & Content)(b & len & Seg & Cell).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Content Base Wide b len Seg)as(_ & _ & Top).
destruct Content as(_ & _ & _ & _ & _ & pos & idx & live & slots & ((NL & NE & _) & KL & KE & _) & _).
unfold contained_word in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem witness_read_keeps_replay input ctxt s0 k en last nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->
FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->ordered_live_replay_block start en ->ordered_live_replay_block start last.
Proof.
intros D start At Initial Nib Prior Saved Run ((hp & ws & lo & hi & bs & storage & H & Layout) & Order).
pose proof Layout as(Lim & _ & Floor & Hi & WsEnd & Ws & Registry & Bs & BsFit & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & StLow & ILow);specialize(ILow _ Ix).
pose proof Registry as(_ & _ & _ & Nibble & _);specialize(Nibble nib Initial).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=guest_table)by exact(path_code _ _ Cs _ _ At).
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(replay_layout_framed_rows start en last hp next ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (after_block_read,en)C eq_refl _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (after_block_read,en)C eq_refl _ _ Run).
- intros a Where;apply(witness_word_kept en last a rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a 0 rv D At H Lim);try assumption;try apply N.le_0_l;
destruct Where as[[->|[(L & U)|[->| ->]]]|[Storage|Index]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);
try pose proof(replay_row_bounds en hp storage a Ready Storage);
try pose proof(replay_row_bounds en hp index a (proj1 Link) Index);lia.
Qed.
End Qz1fb9.

Module Qz1fba.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qz817 Qz81a Qz81b Qz1501 Qz1c0 Qza0f.
Theorem tx_peer_resident_query {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp row key:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->table_bytes row=20 ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->
let a:=table_arrays_at row in resident_table_query(table_address row)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride row)key 20.
Proof.
intros(top & old & fresh & Ptr & A & High & BF & TF & Bs & Ts & Bl & Tx & ND & Group & Bounds) H (_ & Slot) R Width Query Fit a.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply in_or_app;right;now left))as(pre & item & post & E & ((_ & S) & _)).
change(gas_cell s bs 72=Word(table_address item))in S;rewrite Slot in S;injection S as Addr.
assert(I:List.In item old)by(rewrite E;apply in_elt).
destruct(seed_runtime_group s hp _ _ Group)as(IG & _).
assert(Eq:row=item)by(apply(reusable_address_unique s hp hp row item (proj1 R)(proj1(IG item ltac:(apply in_or_app;now left))));congruence).
subst item.
specialize(Query hp old fresh Bl Tx Group).
assert(Away:forall q,List.In q fresh ->apart_from(instance_segments q)row).
{ intros q J;apply(proj2 Group);try(apply in_or_app;auto).
rewrite E,<-app_assoc,map_app in ND;cbn[map]in ND;intros Same.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address row) ND).
rewrite <-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;now right. }
pose proof(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & _ & pos & nxt & live & slots & Lay & _).
pose proof Lay as(_ & _ & _ & _ & Size & _);rewrite Width in Size.
apply resident_from_separation;[lia|exact Size|exact Fit| |].
- intros x X;destruct(Query x X)as(q & b & len & J & Seg & Cell).
pose proof(instance_span s hp q b len (proj1(proj1 Group q ltac:(apply in_or_app;now right))) Seg);unfold contained_word in Cell;lia.
- intros x X;destruct(Query x X)as(q & b & len & J & Seg & Cell).
destruct(proj1(apart_as_segments _ _)(Away q J) b len Seg)as(Hd & Ks & Ns & Os).
unfold table_regions;pose proof(contained_outside _ _ _ _ _ Cell Hd);pose proof(contained_outside _ _ _ _ _ Cell Ks);
pose proof(contained_outside _ _ _ _ _ Cell Ns);pose proof(contained_outside _ _ _ _ _ Cell Os);tauto.
Qed.
End Qz1fba.

Module Qz1fbb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf8b Qze6d Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1615 Qz1fba Qz1501 Qzd79 Qzd78.
Theorem peer_key_index_set_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp item key value ret:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address item) ->truncate_row s hp item ->table_bytes item=20 ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->
mapped s ->has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Active H Slot R Size Query Fit M T K V Run ((old & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Active as(front & _ & _ & Ptr0 & Al & Lim & _ & _ & Bs & _).
unfold heap_ptr_at in Ptr0;rewrite H in Ptr0;injection Ptr0 as <-.
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & BsFit & _ & St & _).
rewrite Bs in B;injection B as <-.
unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _ & Above);specialize(Above _ Slot).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Ptr & _ & Grow).
pose proof(tx_peer_resident_query s bs pl rows n bo arr tx log builder hp item key Active H Slot R Size Query Fit)as Q.
destruct(active_block_peer_set s t bs pl rows n bo arr tx log builder account_index_table (table_address item) key value ret M Active
ltac:(apply in_or_app;right;now left) (proj2 Slot) T K V Fit Query Run)as(New & Words & Counts).
assert(After:exists target,table_address target=table_address item /\table_bytes target=table_bytes item /\truncate_row t stop target).
{ destruct(resident_query_truncate_result s t hp item key value ret R H Al Lim ltac:(rewrite Size;exact Q) M T K V Run)as[Same|(ns & ord & ht & Ht & _ & Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(widen_truncate_row t hp stop item(proj1 Grow)Same)]].
- unfold heap_ptr_at in Ht,Ptr;rewrite Ptr in Ht;injection Ht as <-.
lazymatch type of Moved with truncate_row _ _ ?r => exists r;exact(conj eq_refl(conj eq_refl Moved)) end. }
destruct After as(target & Addr & Width & Done).
assert(Control:forall a,replay_control_word ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Words (n2w 88)(w2n bs+80-88)a).
- left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor.
destruct A as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Linked:linked_block_index t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom & S);split;[now rewrite D|unfold gas_cell;rewrite Control;[exact S|unfold replay_control_word;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(replay_after_owned_tables start s t hp stop ws lo hi bs storage Ptr Grow Layout Order (active_replay_storage t stop bs pl rows n bo arr tx log builder Ptr New) Linked D Byte);[| |exact Control].
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End Qz1fbb.

Module Qz1fbc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qze0f Qz9a9 Qz1fb5 Qzd8d Qzf26.
Local Abbreviation mark := (function_body guestFn_record_pre_state_read).
Import Qz1501 Qz1fbb.
Theorem peer_mark_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->mapped s ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->has_word s(strlit "addr")key ->
evaluate(mark,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Active M Query Fit Arg Run Own;pose proof Active as(hp & _ & _ & H & Al & Lim & _ & _ & Bs & _).
pose proof Own as((h & ws & lo & hi & base & storage & _ & _ & _ & _ & _ & _ & Ws & _ & B & _ & (top & item & Ptr & Slot & Row & Size) & St & _) & Order).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Order _ _ _ Ws Bs St)as(_ & _ & Before);specialize(Before _ Slot).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & k & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Arg;rewrite Arg in Input;injection Input as <-.
apply(ordered_replay_frame start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Se:leaf_table_slot en bs 72(table_address item))by(change(leaf_table_slot(state_frame en)bs 72(table_address item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder key 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder key 20);rewrite Entry;exact Query).
exact(peer_key_index_set_replay start en fin bs pl rows n bo arr tx log builder hp item key (n2w 1) rv Ge Pe Se (truncate_row_frame s en hp item Entry Row) Size Q Fit Me T K V Body (ordered_replay_frame start s en Entry Own)).
Qed.
End Qz1fbc.

Module Qz1fbd.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qz9a8 Qz1fb3.
Import Qza14 Qze75 Qze0f Qz1fb4 Qz1fb6 Qzd0f Qzdfa Qz9cc Qz1fb7 Qz2c1 Qz1dd Qz1d0 Qz11.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Import SourceSemantics.
Import Qz1e3 Qz26 Qz2ef Qz45f Qz1fb8 Qz1fab Qz1fb9 Qz15 Qz7ca.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Import Qz1501 Qz1fbc.
Theorem initialized_withdrawal_prior_replay input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start withdraw entry ->reached withdraw entry block_lookup_tail s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Root At G Addr Fit Query U P Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Lookup.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr rv (reached_root _ _) (path_code _ _ (proj1 M)_ _ Lookup) Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- exact(ordered_replay_frame start s t Fr Own).
- assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
pose proof(peer_mark_replay start en fin bs pl rows n bo arr tx log builder addr val Ge
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Lookup Visit)) Q Fit Arg Mark(ordered_replay_frame start s en Eq Own))as R.
destruct(withdrawal_nibble_bindings input ctxt s0 k entry _ before D Root (reached_trans _ _ _ _ _ _ At Reach))as(nib & Now & Initial).
exact(ordered_replay_frame start last t Exit(witness_read_keeps_replay input ctxt s0 k before last nib rv D (reached_trans _ _ _ _ _ _ Lookup Reach) Initial Now U P Read(ordered_replay_frame start fin before Back R))).
Qed.
End Qz1fbd.

Module Qz1fbe.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Section Protect.
Context {F:Type}(s:state 64 F)(hp ws:word 64)(hi:N)(bs:word 64)(storage index:table_instance).
Lemma separated_replay_words old fresh owns (covered:word 64->N->Prop):
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
instance_group s hp owns(old++fresh) ->
leaf_table_slot s bs 32(table_address storage) ->reusable_instance_ready s hp storage ->
leaf_table_slot s bs 72(table_address index) ->reusable_instance_ready s hp index ->
w2n sponge_frontier<=hi ->hi<=w2n ws ->w2n ws+8<=w2n bs ->w2n bs+80<=w2n hp ->
covered (n2w 88)(w2n bs+80-88) ->
(forall r b len,List.In r old ->instance_segments r b len ->covered b len) ->
forall a,replay_control_word ws hi bs a \/replay_row_word storage a \/replay_row_word index a ->
exists b len,covered b len /\contained_word b len a.
Proof.
intros Block Group St Ready Ix Link Floor Hi Early BsFit Prefix Segments.
assert(OldMember:forall spec peer,List.In spec(block_rows++[account_index_table]) ->
leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->List.In peer old).
{ intros spec peer I (_ & S) P;destruct(row_binding_member s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(seed_runtime_group s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(reusable_address_unique s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember account_index_table index);[apply in_or_app;right;now left|exact Ix|exact Link]).
intros addr [Control|Rows].
- exists(n2w 88),(w2n bs+80-88);split;[exact Prefix|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor.
destruct Control as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Rows as[(b & len & Seg & Cell)|(b & len & Seg & Cell)];exists b,len;split;try exact Cell;
[exact(Segments storage b len StIn Seg)|exact(Segments index b len IxIn Seg)].
Qed.
End Protect.
End Qz1fbe.

Module Qz1fbf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qz1fbe.
Theorem replay_through_protected_regions {F}(start s t:state 64 F)hp stop bs old fresh owns (protected:word 64->N->Prop):
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
instance_group s hp owns(old++fresh) ->protected (n2w 88)(w2n bs+80-88) ->
(forall r b len,List.In r old ->instance_segments r b len ->protected b len) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall b len a,protected b len ->contained_word b len a ->memory t a=memory s a) ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros H P Span Bs Block Group Prefix Sep Dom Byte Ws1 Bs1 Keep ((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & BsFit & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
apply(replay_layout_framed_rows start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte Ws1 Bs1).
intros a Cell;destruct(separated_replay_words s hp ws hi bs storage index old fresh owns protected Block Group St Ready Ix(proj1 Link) ltac:(lia) Hi Early BsFit Prefix Sep a Cell)as(b & len & R & In).
exact(Keep b len a R In).
Qed.
End Qz1fbf.

Module Qz1fc0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd77.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzdfc Qzd75.
Import Parameters.
Import Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz257 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz15 Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1.
Import Qz14b4 Qz13fb Qz13fc Qz146e Qz14af Qz1456 Qz123c Qzd81 Qz146d Qz13f8.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1457 Qz14b6 Qz7db Qz7d2.
Import Qz14b7 Qz14b9 Qzdff Qzd8d Qze0d Qz209 Qz819 Qz257.
Import Qz14ba Qz152d Qz152e Qz152f Qzd74 Qz463 Qz5ed Qz7f2.
Import Qz1530 Qz14bb Qz1523.
Import Qz14fe Qz14fd Qz14d4 Qz1445 Qz143e Qz14eb Qz1505 Qz1531 Qz1508 Qz1507 Qz152a Qz145a.
Import Qz1fbf Qz1308 Qz116e Qz9c3 Qzc81.
Example alloc_preserves_replay_globals:
keeps_key (strlit "ws") outside_state_init alloc_body=true /\ keeps_key (strlit "bs") after_init_name alloc_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem index_allocation_replay {F}(initial s t:state 64 F) bs pl rows n bo arr tx log buf rv:
let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial alloc_body s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
active_block_transaction_tables s bs pl rows n bo arr tx log region ->
active_builder_index s bs pl rows n bo arr tx log region buf ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block initial s ->ordered_live_replay_block initial t.
Proof.
intros region M Base Root Low Before Hi Align KB (hp & old & fresh & H & A & Max & BL & TL & Bs & Ts & B & T & Unique & Gr & Bounds) Index Run.
destruct(Index hp old fresh H B T Gr)as(r & Global & Width & Order & Ready & Apart & Scratch).
set(owns:=builder_protected_segments bs tx(old++fresh)).
assert(Sep:apart_from(with_builder_buffer owns buf)r).
{ intros b k c len [O|O] Seg;[exact(Apart b k c len O Seg)|exact(Scratch b k c len O Seg)]. }
assert(Range:forall b k,with_builder_buffer owns buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L & W & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide b k Seg).
- unfold sourceBase in Low;lia. }
destruct(index_allocation_updates_row_origin initial s t hp r buf rv owns M Base Root H A ltac:(lia) Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia) KB Global Run)
as(top & arrays & Ptr & Al & Span & New & Away & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(replay_through_protected_regions initial s t hp top bs old fresh _ owns H Ptr Span Bs B Gr (or_introl(conj eq_refl eq_refl)) _ D Byte _ _ _).
- intros q b k In Seg;right;right;exists q;split;[apply in_or_app;auto|exact Seg].
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(alloc_body,s)(path_code _ _ (proj1 M) _ _ Root)(proj1 alloc_preserves_replay_globals) _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(alloc_body,s)(path_code _ _ (proj1 M) _ _ Root)(proj2 alloc_preserves_replay_globals) _ _ Run).
- intros b k x O Cell;apply(Words b k x O Cell);unfold contained_word in Cell.
destruct O as[(-> & ->)|[(-> & ->)|(q & In & Seg)]].
+ change(w2n(n2w 88:word 64))with 88 in Cell;unfold sourceBase in Low;lia.
+ lia.
+ assert(Buf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold withdrawal_block_regions,region;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold segment_apart in *;lia.
Qed.
End Qz1fc0.

Module Qz1fc1.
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
Import Qz14b5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz80b Qzd8a Qzd97 Qz9a8 Qzd89.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1501 Qze0f Qz9a9 Qz1455.
Import SourceSemantics.
Import Qz150e Qze78 Qz1456 Qz1510 Qzd0f Qz9cc Qzd22 Qzd2e Qz7ca Qz45e Qz9f8 Qz26 Qza14.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz45f Qz14b6 Qz1511 Qz1512 Qz13fa Qz13fb Qz146e Qz9cc.
Import Qz1554 Qz1555 Qz14bb Qz14ba Qz14b7 Qza12 Qzd77.
Import alignment.
Import Parameters.
Import Qz1556 Qz1557 Qz155c Qz1532 Qz1534 Qz14f9 Qz14d4 Qz1508 Qz14eb Qz1509 Qz14ff.
Import Qz1506.
Import Qz13f7 Qz13f8.
Import Qz155d Qz1fb2 Qz1fbd Qz1fc0 Qz1308 Qz1309.
Theorem initialized_catalog_index_replay input ctxt s0 k entry s t bs pl rows n bo arr tx log buf nib (cell:word 64) pins rv
hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz15.entry_call start (function_body guestFn_process_withdrawals)entry ->
reached (function_body guestFn_process_withdrawals)entry index_body s ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
index_item_inputs s bs pl rows n bo arr tx log builder ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start builder Root At KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(initialized_catalog_index_transfer_invariant input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins 0 rv hp directory segments records zones floor (ordered_live_replay_block start) D Full KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run (N.le_0_l _) (ordered_replay_frame start s (state_frame s) eq_refl Own))as Transfer.
apply(ordered_replay_frame start (state_frame t) t eq_refl).
refine(proj1(Transfer _ _ _)).
- intros p x y Piece Mx Key Active Do O;apply(ordered_replay_frame start y (state_frame y)eq_refl).
exact(index_key_piece_replay start x y p buf bs pl rows n bo arr tx log Piece Mx Key Low Hi Active Do (ordered_replay_frame start (state_frame x)x eq_refl O)).
- intros x y addr val Visit Active Arg Fit Q Read O;apply(ordered_replay_frame start y (state_frame y)eq_refl).
exact(initialized_withdrawal_prior_replay input ctxt s0 k entry x y bs pl rows n bo arr tx log builder addr val D Root (reached_trans _ _ _ _ _ _ At Visit) Active Arg Fit Q U P Read (ordered_replay_frame start (state_frame x)x eq_refl O)).
- intros x y val Visit Key Active Ix Alloc O;apply(ordered_replay_frame start y (state_frame y)eq_refl).
refine(index_allocation_replay start x y bs pl rows n bo arr tx log buf val M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full Visit) _ Low Hi Align Key Active Ix Alloc (ordered_replay_frame start (state_frame x)x eq_refl O)).
change(w2n sponge_frontier)with 2701132496 in Floor;unfold sourceBase;lia.
Qed.
End Qz1fc1.

Module Qz1fc2.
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
Import Qz14b5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz80b Qzd8a Qzd97 Qz9a8 Qzd89.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1501 Qze0f Qz9a9 Qz1455.
Import SourceSemantics.
Import Qz150e Qze78 Qz1456 Qz1510 Qzd0f Qz9cc Qzd22 Qzd2e Qz7ca Qz45e Qz9f8 Qz26 Qza14.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz45f Qz1511 Qz1512 Qz13fb Qz146e Qz9cc.
Import Qz14b6 Qz1516 Qz14a4 Qz1519 Qz1517 Qz151a Qz8a5 Qzaff Qz13fa Qz7b2 Qz7b0 Qz7b1 Qz9f1 Qzd89 Qz7ca Qz257 Qzb1b Qza1 Qz9af.
Import Qz1480 Qz1556 Qz1521 Qz14bb Qzd77.
Import alignment.
Import Qz155d Qz1532 Qz14d4 Qz1508 Qz1509 Qz14ff Qz14eb.
Import Qz1506.
Import Qz1fc1 Qz1308.
Theorem catalog_iteration_index_replay input ctxt s0 k body en w pl rows n bo arr idx buf (cell:word 64) pins nib b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_withdrawals)body ->
reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->

reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x index_body u ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x (w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->pinned_sources u(w_ts w)pins ->
separated_builder_index u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
ordered_live_replay_block start u ->ordered_live_replay_block start z.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor Own.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ Cs _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)builder_key=Some(ValWord buf)).
{ rewrite(withdrawal_reached_builder_key body u _ Ce Full),<-(withdrawal_reached_builder_key body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cm (eq_refl:keeps_key nibble_key after_mpt_calls system_incorporate_call=true) Hit));exact Nib. }
destruct(withdrawal_key_at_merge en bo arr idx w W (initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
refine(initialized_catalog_index_replay input ctxt s0 k body u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w) buf nib cell pins val
hp directory segments records zones floor D Root Full Key Ni NL Floor Before ltac:(lia) Align Hi (withdrawal_pinned_transaction_rows pins Off) G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run Own).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
exact(iteration_index_item_operand start x u pre (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) buf M (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ B It))) Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia) HH).
Qed.
End Qz1fc2.

Module Qz1fc3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qze0e Qza01 Qzd5 Qza07.
Import Qz1fb1.
Theorem active_key_buffer_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:
let buf:=block_key_address bs in active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf)52 ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intro buf;apply(active_scratch_region_replay start s t bs pl rows n bo arr tx log builder buf 52).
- exact(active_key_region bs pl rows n bo arr tx log builder).
- lia.
Qed.
End Qz1fc3.

Module Qz1fc4.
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
Import Qze0e Qza01.
Import alignment.
Import Qz1fb3 Qz1309 Qz1308.
Theorem mark_active_code_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros M G addr FitKey Addr Run Own;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(ordered_replay_frame start fin t Exit).
exact(tx_set_preserves_replay start en fin bs pl rows n bo arr tx log builder row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia) Covered Body (ordered_replay_frame start s en Entry Own)).
Qed.
End Qz1fc4.

Module Qz1fc5.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819 Qz818.
Import Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qza1 Qz1dd Qz2ef Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84 Qzd7f Qza01.
Import Qze85 Qz1fc3 Qz1fc4 Qz1309 Qz1308 Qz12fa.
Lemma replay_same_data {F}(start s t:state 64 F):
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros Same D B (Live & O);injection Same as Mem G;split.
- apply(live_replay_block_transfer start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(slot_order_transfer s t);try now rewrite G.
+ intros bs off tab _ _ (H & V);split;[now rewrite <-D|unfold gas_cell in *;now rewrite Mem in V].
+ exact O.
Qed.
Import Qz9d9 Qz819 Qzd78.
Theorem active_code_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros buf M G Buf Lo Floor Run Own.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(replay_same_data start s t Data Dom Byte Own).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
pose proof(replay_same_data start s en Before De Be Own)as Oe.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0;
pose proof(active_key_buffer_replay start entry z bs pl rows n bo arr tx log builder Ge0 Lo Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around (ordered_replay_frame start en entry eq_refl Oe))as Oz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
pose proof(mark_active_code_replay start u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write (ordered_replay_frame start z u eq_refl Oz))as Om.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(replay_same_data start mid t All);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Om].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qz1fc5.

Module Qz1fc6.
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
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzdfc Qzd75.
Import Parameters.
Import Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz257 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz15 Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1.
Import Qz7b0 Qz14a5 Qz14bb Qz1523 Qz145a Qze00 Qz13fc Qz1456 Qzd77.
Import Qz1547 Qz1532 Qz1549 Qz1509 Qz1552 Qz1531 Qz1508 Qz14eb Qz14d4 Qz1507 Qz1551 Qz153b Qz1546 Qz1539 Qz14d1 Qz1501.
Import Qz1506.
Import Qz1548 Qz14d2 Qz1541.
Theorem catalog_vector_unchanged {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones frame f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
catalog_directory u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
(forall a,cells frame a ->exists base len,catalog_protected_region segments records zones base len /\contained_word base len a) ->
forall a,cells frame a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Geometry.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(path_code _ _ (proj1 Mb) _ _ At)as C.
assert(Vec:List.In f builder_vector_changes)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f Qz14a5.withdrawal_account_changes)by(cbn[Qz14a5.withdrawal_account_changes map List.In]in *;tauto).
pose proof(account_vector_body f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,has_word u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_nonce_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(vector_code_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_remove_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
destruct Snapshot as(old & fresh & Bl & Tx & Group & Sep).
assert(EntryDir:framed_directory_entry u frame).
{ refine(directory_from_iterator_key u hp directory key segments (catalog_regions records zones) frame bs pl rows n bo arr tx log builder old fresh
(catalog_directory_resident u hp directory segments records zones Dir) A Bound K Fit Words Bl Tx Group _ _ _).
- intros r base len In Sg;apply(proj1(Sep r ltac:(apply in_or_app;now right) base len Sg)).
- intros x X;destruct(Geometry x X)as(base & len & R & Cell);exact(proj1(catalog_protected_word _ _ _ _ _ _ R Cell)).
- intros x X;destruct(Geometry x X)as(base & len & R & Cell);exact(proj2(catalog_protected_word _ _ _ _ _ _ R Cell)). }
assert(Setup:forall x,reached cmd u(function_body guestFn_bal_ensure_account)x ->framed_directory_entry x frame)by(intros x Here;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(removal_lookup false)x ->resident_directory_entry x frame)by(intros x Here;apply framed_directory_readable;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_intror eq_refl))).
refine(directory_vector_change start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At (proj1 Dir) (proj2 Bound) Setup _ Run).
intros x Here;exact(directory_removal_layout cmd start en u x frame Vbody (proj1 M) Root (reached_trans _ _ _ _ _ _ Bsite At) Removal Here).
Qed.
End Qz1fc6.

Module Qz1fc7.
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
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzdfc Qzd75.
Import Parameters.
Import Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz257 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz15 Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1.
Import Qz7b0 Qz14a5 Qz14bb Qz1523 Qz145a Qze00 Qz13fc Qz1456 Qzd77.
Import Qz1547 Qz1532 Qz1549 Qz1509 Qz1552 Qz1531 Qz1508 Qz14eb Qz14d4 Qz1507 Qz1551 Qz153b Qz1541 Qz1546 Qz1539 Qz14d1 Qz14d2 Qz1501.
Import Qz1506.
Import Qz1fc6 Qz9c3.
Theorem catalog_vector_regions {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
catalog_directory u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
exists stop,heap_ptr_at z stop /\w2n hp<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") /\
FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals u)(strlit "bs") /\
forall base len a,catalog_protected_region segments records zones base len ->contained_word base len a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(path_code _ _ (proj1 Mb) _ _ At)as C.
assert(Vec:List.In f builder_vector_changes)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Safe:check_marks [] cmd=true /\writes_other_heap cmd=true /\excludes_site mem_init_mark after_memory_init cmd=true /\
keeps_key(strlit "bs")after_init_name cmd=true /\keeps_key(strlit "ws")outside_state_init cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
first [lookup_merge_table_body Look (function_body guestFn_add_balance_change)
|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)
|lookup_merge_table_body Look (function_body guestFn_add_code_change)
|lookup_merge_table_body Look (function_body guestFn_add_storage_write)
|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)
|lookup_merge_table_body Look (function_body guestFn_remove_storage_write)];
repeat split;reflexivity. }
destruct Safe as(Marks & Pure & NoInit & Block & Ws).
destruct(returning_marked_heap_floor cmd u z (w2n hp) rv C Marks Pure NoInit
(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)(proj2 Bound)))) Run)as(stop & Ptr & Grow).
exists stop;split;[exact Ptr|split;[exact Grow|split;[exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(cmd,u) C Ws _ _ Run)|split;[exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(cmd,u) C Block _ _ Run)|]]]].
intros q len a Reg In.
set(frame:=sender_snapshot (contained_word q len)(memory u)).
refine(catalog_vector_unchanged start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones frame f vs cmd ls rt rv
M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand _ a In).
intros addr Inside;exists q,len;exact(conj Reg Inside).
Qed.
End Qz1fc7.

Module Qz1fc8.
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
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzdfc Qzd75.
Import Parameters.
Import Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz257 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz15 Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1.
Import Qz7b0 Qz14a5 Qz14bb Qz1523 Qz145a Qze00 Qz13fc Qz1456 Qzd77.
Import Qz1547 Qz1532 Qz1549 Qz1509 Qz1552 Qz1531 Qz1508 Qz14eb Qz14d4 Qz1507 Qz1551 Qz153b Qz1541 Qz1546 Qz1539 Qz14d1 Qz14d2 Qz1501.
Import Qz1506.
Import Qz1fc6 Qz9c3.
Import Qz1fc7 Qz1fbf Qz1308.
Theorem catalog_vector_replay {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
catalog_directory u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->
catalog_protected_region segments records zones (n2w 88)(w2n bs+80-88) ->
ordered_live_replay_block start u ->ordered_live_replay_block start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Bs Prefix Own.
destruct(catalog_vector_regions start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand)as(stop & Ptr & Grow & Ws & B & Keep).
destruct Snapshot as(old & fresh & Bl & Tx & Group & Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(replay_through_protected_regions start u z hp stop bs old fresh _ (catalog_protected_region segments records zones)
(proj1 Dir) Ptr Grow Bs Bl Group Prefix _ D Byte Ws B Keep Own).
intros r base len I Seg;apply(Sep r);[apply in_or_app;now left|exact Seg].
Qed.
End Qz1fc8.

Module Qz1fc9.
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
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzdfc Qzd75.
Import Parameters.
Import Qz144b Qz1455 Qz147d Qz7b2 Qz14a6 Qz14b2 Qz3c6 Qz306 Qz5d8 Qz257 Qz1ee Qz465 Qz30f Qz309 Qzc8c Qz30a Qzaf Qz15 Qz30c Qz45e Qz633 Qz7b1 Qzd04 Qzb1b Qz248 Qz9af Qz7b4 Qz1476 Qz14b3 Qza1.
Import Qz7b0 Qz14a5 Qz14bb Qz1523 Qz145a Qze00 Qz13fc Qz1456 Qzd77.
Import Qz1547 Qz1532 Qz1549 Qz1509 Qz1552 Qz1531 Qz1508 Qz14eb Qz14d4 Qz1507 Qz1551 Qz153b Qz1541 Qz1546 Qz1539 Qz14d1 Qz14d2 Qz1501.
Import Qz1506.
Import Qz1fc6 Qz9c3.
Import Qz1fc7 Qz1fbf Qz1308.
Import Qz1fc8 Qz1765 Qz14ff Qz1445.
Theorem catalog_vector_replay_from_floor {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones floor f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
catalog_directory u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->
96<=w2n bs ->w2n bs+80<=floor<=w2n hp ->catalog_address_floor directory records zones floor ->
ordered_live_replay_block start u ->ordered_live_replay_block start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snap Operand Bs Low Range Floor.
set(prefix:=n2w 88:word 64);set(len:=w2n bs+80-88).
assert(L:w2n prefix=88)by reflexivity.
destruct(protect_catalog_prefix u hp directory segments records zones floor prefix len Dir Floor ltac:(lia) ltac:(unfold len;lia) ltac:(unfold len;lia) (proj2 Range))as(Directory & Prefix).
refine(catalog_vector_replay start en b u z bs pl rows n bo arr tx log builder hp directory (protect_early_region segments prefix len) records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Directory A Bound _ Operand Bs Prefix).
destruct Snap as(old & fresh & Bl & Tx & Group & Sep);exists old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
intros item I q k Sg;destruct(Sep item I q k Sg)as((p & n0 & Part & Lo & Hi) & Outside).
split;[exists p,n0;exact(conj(or_introl Part)(conj Lo Hi))|exact Outside].
Qed.
End Qz1fc9.

Module Qz1fca.
Import Qzd77.
Import Base.
Import words.
Import panSem.
Import Qzc45 Qza12 Qz848 Qz1bd Qz12c Qzd7b.

Lemma different_row_addresses {F}(s:state 64 F) bs specs items:
List.Forall2(represents_block_row s bs)specs items ->List.NoDup(map table_address items) ->
forall x y,List.In x specs ->List.In y specs ->x<>y ->
exists r q,List.In r items /\List.In q items /\represents_block_row s bs x r /\represents_block_row s bs y q /\table_address r<>table_address q.
Proof.
intros P;induction P as[|spec item more rest Bind Rows IH];intros Unique x y X Y Ne;[contradiction|].
inversion Unique as[|addr addrs Outside Tail];subst.
destruct X as[<-|X],Y as[<-|Y];[contradiction| | |].
- destruct(Qzd7b.row_binding_member s bs more rest y Rows Y)as(pre & q & post & Eq & By).
assert(In:List.In q rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists item,q;split;[left;reflexivity|split;[right;exact In|split;[exact Bind|split;[exact By|]]]].
intro E;apply Outside;rewrite E;now apply in_map.
- destruct(Qzd7b.row_binding_member s bs more rest x Rows X)as(pre & r & post & Eq & Bx).
assert(In:List.In r rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists r,item;split;[right;exact In|split;[left;reflexivity|split;[exact Bx|split;[exact Bind|]]]].
intro E;apply Outside;rewrite <-E;now apply in_map.
- destruct(IH Tail x y X Y Ne)as(r & q & Ir & Iq & Bx & By & Apart).
exists r,q;split;[right;exact Ir|split;[right;exact Iq|auto]].
Qed.

Import Qz84d Qz1a0 Qzd81 Qz819.
Open Scope N_scope.




Import Qz1450.



Import Qzd80 Qzd78 Qzd79 Qzd7d.
End Qz1fca.

Module Qz1fcb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qz1fca.
Lemma bound_replay_peer {F}(s:state 64 F)bs specs items pre item post row spec peer hp owns:
List.Forall2(represents_block_row s bs)specs items ->List.NoDup(map table_address items) ->
instance_group s hp owns items ->items=pre++item::post ->List.In row specs ->List.In spec specs ->row<>spec ->
gas_cell s bs(record_offset row)=Word(table_address item) ->
leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->
List.In peer(pre++post).
Proof.
intros Rows ND Group Split Ir Is Ne Slot (_ & Bind) Ready.
destruct(different_row_addresses s bs specs items Rows ND row spec Ir Is Ne)as(x & y & Ix & Iy & ((_ & X) & _) & ((_ & Y) & _) & Diff).
rewrite Slot in X;injection X as Ex;rewrite Bind in Y;injection Y as Ey.
destruct(seed_runtime_group s hp owns items Group)as(G & _).
assert(E:peer=y)by(apply(reusable_address_unique s hp hp peer y Ready(proj1(G y Iy)));congruence).
subst peer;rewrite Split in Iy;apply in_app_or in Iy as[L|[E|R]];[apply in_or_app;auto|subst y;congruence|apply in_or_app;auto].
Qed.
End Qz1fcb.

Module Qz1fcc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qz144a Qz1fcb Qz15 Qz1dd Qz1d0 Qz1e3 Qz2ef.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Theorem active_union_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder br tr dst src ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
mapped start ->reached Qz15.entry_call start union_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
record_offset br<>32 ->record_offset br<>72 ->gas_cell s bs(record_offset br)=Word dst ->
gas_cell s tx(record_offset tr)=Word src ->has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros owns M At (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Bin Tin Sizes NotSt NotIx D S Dst Src Run ((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & _ & Ws & _ & B & _ & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in B;injection B as <-. unfold heap_ptr_at in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as <-;injection Old as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(Subset:forall r,List.In r old ->List.In r(old++fresh))by(intros;apply in_or_app;auto).
assert(OG:instance_group s hp owns old)by(split;[intros r I;exact(proj1 Group r(Subset r I))|intros r q I J;exact(proj2 Group r q(Subset r I)(Subset q J))]).
assert(ND:List.NoDup(map table_address old))by(rewrite map_app in Unique0;now apply NoDup_app_remove_r in Unique0).
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(group_union_returns start s hp owns pre item (post++fresh) other M At ltac:(congruence) ltac:(congruence) Peer
ltac:(congruence) Unique Bounds t ret H Al Limit Group Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(Peers:forall spec peer,List.In spec(block_rows++[account_index_table]) ->br<>spec ->leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->List.In peer(pre++(post++fresh))).
{ intros spec peer Member Ne Slot Ready0.
pose proof(bound_replay_peer s bs _ old pre item post br spec peer hp owns Block ND OG OldEq Bin Member Ne ltac:(congruence) Slot Ready0)as InP.
apply in_app_or in InP as[L|R];apply in_or_app;[now left|right;apply in_or_app;now left]. }
assert(StIn:List.In storage(pre++(post++fresh)))by(apply(Peers(Build_record_table 32 20 24 32));[cbn[block_rows List.app List.In];tauto|intros ->;apply NotSt;reflexivity|exact St|exact Ready]).
assert(IxIn:List.In index(pre++(post++fresh)))by(apply(Peers account_index_table);[apply in_or_app;right;now left|intros ->;apply NotIx;reflexivity|exact Ix|exact(proj1 Link)]).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(replay_layout_framed_rows start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (union_body,s)(path_code _ _ (proj1 M)_ _ At)eq_refl _ _ Run).
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (union_body,s)(path_code _ _ (proj1 M)_ _ At)eq_refl _ _ Run).
- intros addr [Control|Rows].
+ apply(Keep (n2w 88)(w2n bs+80-88)addr);[left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(w2n sponge_frontier)with 2701132496 in Floor.
destruct Control as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct Rows as[(b & len & Seg & Cell)|(b & len & Seg & Cell)];apply(Keep b len addr);try exact Cell;right;[exists storage|exists index];auto.
Qed.
End Qz1fcc.

Module Qz1fcd.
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
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz15d5 Qz1454 Qz144e Qz144c.
Import Qz15df Qz1fcc Qz1309 Qz1308.
Theorem withdrawal_union_field_replay {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder off:
mapped initial ->reached Qz15.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(union_field_call off,s)=(None,t) ->ordered_live_replay_block initial s ->ordered_live_replay_block initial t.
Proof.
intros M At In G Run Own.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(matched_withdrawal_rows off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
apply(ordered_replay_frame initial end_ t Exit).
apply(active_union_replay initial en end_ bs pl rows n bo arr tx log builder br tr (table_address target) (table_address source) val M
(reached_child _ _ _ _ _ _ At Edge) Ge Brow Tr Width);try assumption.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- exact(ordered_replay_frame initial s en Entry Own).
Qed.
End Qz1fcd.

Module Qz1fce.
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
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz15d5 Qz1454 Qz144e Qz144c.
Import Qz15df Qz2c1 Qz7f1 Qz459.
Local Abbreviation body := (function_body guestFn_merge_tx_into_block).
Import Qz1fcd Qz1309 Qz1308.
Theorem active_withdrawal_merge_replay {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder storage rv:
mapped initial ->reached Qz15.entry_call initial body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
96<=w2n bs ->leaf_table_slot s tx 32 storage ->gas_cell s storage 24=Word(n2w 0) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block initial s ->ordered_live_replay_block initial t.
Proof.
intros M Root G Prior Slot Count R Own.
assert(Start:reached body s body s)by(apply reached_root).

do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(returning_sequence p0 q0 _ _ _ eq_refl R)as(mid & Run & Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached body s (union_field_call off) st)by(eapply reached_child;[exact Start|apply seq_left_run]);
pose proof(withdrawal_union_field_replay initial st mid bs pl rows n bo arr tx log builder off M (reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G Run Own)as NextReplay;
destruct(active_withdrawal_one_union initial st mid bs pl rows n bo arr tx log builder (n2w 88) storage off M
(reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G ltac:(reflexivity) Prior Slot Count Run)as(New & NewSlot & NewCount & K);
clear Own G Slot Count K At;rename NextReplay into Own,New into G,NewSlot into Slot,NewCount into Count end end;
lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached body s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>assert(Outer:withdrawal_empty_outer u)end.
{ exists tx,storage;destruct G as(h & old & fresh & _ & _ & _ & _ & _ & _ & T & _);exact(conj T(conj Slot Count)). }
exact(ordered_replay_frame initial _ t(empty_outer_tail_frame _ t rv Outer R)Own).
Qed.
End Qz1fce.

Module Qz1fcf.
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
Import Qz14b5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz80b Qzd8a Qzd97 Qz9a8 Qzd89.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1501 Qze0f Qz9a9 Qz1455.
Import SourceSemantics.
Import Qz150e Qze78 Qz1456 Qz1510 Qzd0f Qz9cc Qzd22 Qzd2e Qz7ca Qz45e Qz9f8 Qz26 Qza14.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz45f Qz1511 Qz1512 Qz13fb Qz146e Qz9cc.
Import Qz14b6 Qz14a4 Qz1519 Qz1517 Qz151a Qz8a5 Qzaff Qz13fa Qz7b2 Qz7b0 Qz7b1 Qz9f1 Qzd89 Qz7ca Qz257 Qzb1b Qza1 Qz9af.
Import Qz1521 Qz14a5 Qz1480.
Import Qz1481 Qz1528 Qz14bb Qzd77 Qz151f Qz7f8 Qz1515 Qz1514 Qz1513 Qz1483 Qz144c Qz1516.
Import alignment.

Import Qz1537 Qz1553 Qz155e Qz1506 Qz1563 Qz1562 Qzf0f Qz145a Qz1534 Qza01 Qz14f9 Qz14d4 Qz1508 Qz14eb Qz1509 Qz14ff Qz1532 Qza0.

Import Qz1564 Qz1fc2 Qz1fc5 Qz1fc9 Qz1fce Qz1308 Qz1309.
Theorem catalog_account_scan_replay input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_withdrawals)body ->reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
evaluate(system_incorporate_call,en)=(None,fin) ->
active_block_transaction_tables en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
pinned_sources en(w_ts w)pins ->
withdrawal_scan_catalog en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->w2n(w_bs w)+80<=floor ->
ordered_live_replay_block start en ->ordered_live_replay_block start fin.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Group Pin Catalog NibFloor SpongeFloor PrefixBound Own.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(path_code _ _ (proj1 M) _ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
destruct(returning_merge_stages en fin C Merge)as(b & next & tail & z & val & B & Build & B0 & E & E0 & TailRun & Last & Clock).
pose proof(path_code _ _ C _ _ B)as Cb.
destruct(withdrawal_builder_account_stages b next Cb Build)as(first & mid & Here & Entry & Loop & Tail & Exit).

pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(row_binding_member en tx tx_rows fresh (Build_record_table 16 20 24 32) Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:leaf_table_slot b tx 16(table_address item))by(change(leaf_table_slot(state_frame b)tx 16(table_address item));rewrite B0;exact Slot).
assert(Peer:account_write_member en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,state_frame(state_frame x)=state_frame x)
by(intros [];reflexivity).
destruct(withdrawal_key_at_merge en bo arr idx w W
(initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(block_key_address bs))in KeyLow.
change(w2n(block_key_address bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=block_key_address bs)in KeyId;rewrite <-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
ordered_live_replay_block start y /\active_block_transaction_tables y bs pl rows n bo arr tx log builder /\pinned_sources y tx pins /\
account_write_member y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(state_frame first)).
{ rewrite Entry,B0;split;[exact(ordered_replay_frame start en (state_frame en)eq_refl Own)|];split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en (state_frame en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en) Catalog). }
assert(Step:normal_frame builder_incorporation_call b Q account_scan_body).
{ intros x out r It Body Good Init.
pose proof Init as(_ & Gx & _ & Px & _ & _).
assert(Aw:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ pose proof(captured_account_write_table b x tx (table_address item) Cb Tb SlotB It)as Saved.
intros aw Loc;unfold has_word in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(path_code _ _ Cb _ _ It)as Cx.
refine(checked_normal_frame_control account_scan_body x Q Cx (fun _=>false) account_scan_writer (account_scan_writer_calls _ x Q Cx _) ltac:(intros q X;discriminate X) account_scan_body ltac:(vm_compute;reflexivity) x out r(reached_root _ _) Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run (InitialReplay & Gu & Pu & Present & Cell & Current).
unfold listed_builder_call in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame (state_frame u) u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u)) Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & AlignU & LimitU & _ & FitTx & BsU & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
assert(Change:ordered_live_replay_block start result /\exists top more rs zs,w2n h<=w2n top /\directory_growth h parts records zones more rs zs /\
catalog_directory result top directory more rs zs /\catalog_table_snapshot result top bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables result bs pl rows n bo arr tx log builder /\
separated_builder_index result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory result a=memory u a) /\retains_account_write u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup (function_body guestFn_get_code).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) Under))as Mu.
destruct(initialized_withdrawal_key_address input ctxt s0 k body _ u D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
split;[exact(active_code_replay start u result bs pl rows n bo arr tx log builder v Mu Gu Key KeyLow KeyEnd Run (ordered_replay_frame start (state_frame u)u eq_refl InitialReplay))|].
destruct(catalog_indexed_get_code u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly (proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write).
pose proof(indexed_get_code_change input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(separated_builder_index_active u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup (function_body guestFn_idx_start_account).
split;[exact(catalog_iteration_index_replay input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor (ordered_replay_frame start (state_frame u)u eq_refl InitialReplay))|].
destruct(owned_catalog_iteration_index_change input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib 0 b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge (N.le_0_l _) B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[withdrawal_account_changes map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)account_vector_targets).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup (function_body guestFn_add_balance_change)|lookup_merge_table_body Lookup (function_body guestFn_add_nonce_change)|
lookup_merge_table_body Lookup (function_body guestFn_add_code_change)|lookup_merge_table_body Lookup (function_body guestFn_bal_remove_change)];
cbn[account_vector_targets List.In];tauto. }
assert(Query:forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(account_scan_vector_query start x u f cmd key bs pl rows n bo arr tx log builder (proj1 M)
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) It) Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:table_address q=table_address item).
{ pose proof(proj1 Px)as SlotI;change(gas_cell x tx 16=Word(table_address item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(account_write_member_in_group x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q (in_or_app _ _ _ (or_intror Member))))as Qready.
pose proof(proj1(proj1 All item (in_or_app _ _ _ (or_intror InI))))as Iready.
pose proof(reusable_address_unique x h0 h0 q item (fresh_instance_is_reusable x h0 q Qready)
(fresh_instance_is_reusable x h0 item Iready) EqAddr)as ->.
exact(proj2 Present). }
split.
* refine(catalog_vector_replay_from_floor start en b u result bs pl rows n bo arr tx log builder h directory parts records zones floor f vs cmd ls rt v M (declaration_base _ _ _ D) ToMerge Names Lookup B Under Run Dir AlignU _ Snapshot Query BsU ltac:(lia) ltac:(lia) HeapFloor (ordered_replay_frame start (state_frame u)u eq_refl InitialReplay));lia.
* refine(catalog_indexed_vector_transfer start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M (declaration_base _ _ _ D) ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Query). }
destruct Change as(Replay & top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write).
split;[exact(ordered_replay_frame start result (state_frame result)eq_refl Replay)|];split;[exact GroupResult|split;[exact(pinned_sources_frame u result tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Run)) Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _ (or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result (state_frame result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(catalog_address_floor_after_growth h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|].
exact(withdrawal_scan_regions_grow h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia) FitTx ltac:(lia) ltac:(lia) ltac:(lia) Regions). }
pose proof(normal_frame_loop builder_incorporation_call b Q outer_guard account_scan_body Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(ReplayM & Gm & Pins & _ & Value & _).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:withdrawal_empty_outer mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0 (Exit Empty))as EqTail.
apply(ordered_replay_frame start z fin Last).
refine(active_withdrawal_merge_replay start tail z bs pl rows n bo arr tx log builder tab val M (reached_trans _ _ _ _ _ _ ToMerge E)
ltac:(change(active_block_transaction_tables(state_frame tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm)
ltac:(lia) ltac:(change(leaf_table_slot(state_frame tail)tx 32 tab);rewrite EqTail;exact Slot32)
ltac:(change(gas_cell(state_frame tail)tab 24=Word(n2w 0));rewrite EqTail;exact Zero) TailRun _).
apply(ordered_replay_frame start (state_frame mid)tail);[rewrite FrameId;exact EqTail|exact ReplayM].
Qed.
End Qz1fcf.

Module Qz1fd0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qz9a8 Qz1fb3.
Import Qza14 Qze75 Qze0f Qz1fb4 Qz1fb6 Qzd0f Qzdfa Qz9cc Qz1fb7 Qz2c1 Qz1dd Qz1d0 Qz11.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Import SourceSemantics.
Import Qz1e3 Qz26 Qz2ef Qz45f Qz1fb8 Qz1fab Qz1fb9 Qz15 Qz7ca.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Theorem initialized_withdrawal_lookup_replay input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start withdraw entry ->reached withdraw entry opt s ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
96<=w2n key ->w2n key+20<=w2n bs ->has_word s(strlit "addr")key ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Root Opt Prior Saved G Low Fit Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Opt)as At.
apply(withdrawal_optional_replay start s t bs pl rows n bo arr tx log builder key rv (path_mapped _ _ _ _ M At)G Low Fit Arg);try assumption.
intros before last v Visit _ _ Ready End _.
destruct(withdrawal_nibble_bindings input ctxt s0 k entry _ before D Root (reached_trans _ _ _ _ _ _ Opt Visit))as(nib & Now & Initial).
exact(witness_read_keeps_replay input ctxt s0 k before last nib v D (reached_trans _ _ _ _ _ _ At Visit) Initial Now Prior Saved End Ready).
Qed.
End Qz1fd0.

Module Qz1fd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb0 Qz9b Qz1a0 Qz1e Qzb Qz197 Qz640 Qz5cb Qz3d4 Qz1e2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1 Qz432.
Import Qz257 Qzafe Qza03 Qzcf3 Qzcf4 Qzc81 Qz382.
Import Qzb1b.
Import Qz1d0 Qz1dd Qz2ef Qz9c3 Qzc41 Qz10b8 Qz1308 Qz12fb Qz1309.
Theorem ordered_lookup_at_binding {F} root(start owner s t:state 64 F)ret:
mapped s ->reached root start(function_body guestFn_get_account)s ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
(forall args ls rt val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->
lookup_code(code s)(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,rt)) ->
reached root start(function_body guestFn_get_account_optional)(set_locals ls(dec_clock s)) ->
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
ordered_live_replay_block owner z) ->ordered_live_replay_block owner t.
Proof.
intros Map Site Run Optional.
rewrite get_account_shape in Site,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(args & pc & ls & rt & val & z & last & A & L & At & Get & Next & Tail & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)Fn L)as ->.
pose proof(Optional args ls rt val z A L At Get)as Z.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(ordered_replay_frame owner z b eq_refl Z)as B.
pose proof B as ((hp & ws & lo & hi & bs & storage & Hp & Hi & _) & _).
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
apply(ordered_replay_frame owner u t Exit).
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->];[|exact B].
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None Mb (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (empty_sender_call,b)(proj1 Mb)eq_refl _ _ Call)as WS.
pose proof(run_keeps_key _ _ (proj1 block_pointer_after_init) (empty_sender_call,b)(proj1 Mb)eq_refl _ _ Call)as BS.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory b a)by(intros a Old;apply(empty_sender_call_frame b u hp Mb Hp Hi Call);lia).
apply(ordered_replay_layout_older owner b u hp Hp D WS BS W B).
exact(live_replay_block_older owner b u hp stop Hp H(proj1 Bounds)(proj2 Bounds) D Byte WS BS W(proj1 B)).
Qed.
End Qz1fd1.

Module Qz1fd2.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qz9a8 Qz1fb3.
Import Qza14 Qze75 Qze0f Qz1fb4 Qz1fb6 Qzd0f Qzdfa Qz9cc Qz1fb7 Qz2c1 Qz1dd Qz1d0 Qz11.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Import SourceSemantics.
Import Qz1e3 Qz26 Qz2ef Qz45f Qz1fb8 Qz1fab Qz1fb9 Qz15 Qz7ca.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Import Qz1fd0 Qz1fd1.
Theorem initialized_withdrawal_get_account input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start withdraw entry ->reached withdraw entry(function_body guestFn_get_account)s ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
96<=w2n key ->w2n key+20<=w2n bs ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Root Visit Prior Saved Gr Lo Hi Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Visit))as Ms.
apply(ordered_lookup_at_binding withdraw entry start s t rv Ms Visit Run).
intros args ls rt val z A L At Get.
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Arg;rewrite Arg in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?en)=_=>exact(initialized_withdrawal_lookup_replay input ctxt s0 k entry en z bs pl rows n bo arr tx log builder key val D Root At Prior Saved Gr Lo Hi eq_refl Get(ordered_replay_frame start s en eq_refl Own))end.
Qed.
End Qz1fd2.

Module Qz1fd3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qzd6c Qzdee Qzd71 Qz1fb9.
Theorem journal_prefix_replay {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp next:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n log ->heap_ptr_at s hp ->heap_ptr_at t next ->w2n hp<=w2n next<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
journal_older_frame s t hp log ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros (h & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Log Hp Next Span D Byte W B Journal ((prev & ws & lo & hi & base & storage & Old & Layout) & Order).
pose proof Layout as(_ & _ & Floor & Hi & WsEnd & Ws & _ & Bg & Fit & (top & index & Ptr & Ix & Link & IdxSize) & St & Ready & _).
rewrite Bs in Bg;injection Bg as <-. unfold heap_ptr_at in Ptr,Hp,Old,H;rewrite Hp in Ptr,Old,H;injection Ptr as <-;injection Old as <-;injection H as <-.
destruct(Order _ _ _ Ws Bs St)as(Early & _).
assert(OldMember:forall spec peer,List.In spec(block_rows++[account_index_table]) ->
leaf_table_slot s bs(record_offset spec)(table_address peer) ->reusable_instance_ready s hp peer ->List.In peer old).
{ intros spec peer I (_ & S) P;destruct(row_binding_member s bs _ _ spec Block I)as(before & p & after & E & ((_ & S') & _)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(seed_runtime_group s hp _ _ Group)as(Items & _).
assert(Eq:peer=p)by(apply(reusable_address_unique s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember account_index_table index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Away:forall row,List.In row old ->forall a,replay_row_word row a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros row In a (b & len & Seg & Cell) Contact.
destruct(proj1 Group row ltac:(apply in_or_app;now left))as(_ & Apart).
pose proof(Apart log journal_bytes b len ltac:(left;right;right;right;left;right;auto) Seg)as Dis.
unfold contained_word in Cell;unfold segment_apart in Dis;lia. }
apply(replay_layout_framed_rows start s t hp next ws lo hi bs storage index Next Span Layout Order Ix Link IdxSize D Byte W B).
intros a [Control|[S|I]].
- apply Journal;destruct Control as[->|[(L & U)|[->| ->]]];try rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply Journal;[exact(proj2(replay_row_bounds s hp storage a Ready S))|exact(Away _ StIn a S)].
- apply Journal;[exact(proj2(replay_row_bounds s hp index a (proj1 Link) I))|exact(Away _ IxIn a I)].
Qed.
End Qz1fd3.

Module Qz1fd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f Qz822.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz12c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf8 Qzdf7 Qzc7.
Import Qzd7f Qz156b.
Import Qz1fd3 Qz1fb3 Qz1309 Qz1308 Qzd7b.
Theorem withdrawal_jset_replay {F}(start s t:state 64 F)bo arr idx w key val ret pl rows n builder:
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")(w_wr w) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros M State Passive Log Lo Bound T K V Run Own.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)(w_wr w) key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(active_withdrawal_journal_frame s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(WS:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BS:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(journal_prefix_replay start s en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder hp next Passive Log H Hn Span D B WS BS Write Own)as Pre.
pose proof In as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wr & _).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
pose proof Entry as(_ & _ & _ & _ & _ & _ & Room & _).
assert(Fit:w2n(w_bs w)+80<=dimword 64)by(pose proof(w2n_lt(w_ts w));lia).
apply(ordered_replay_frame start fin t Frame).
exact(tx_set_preserves_replay start en fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder spec(w_wr w)key val rv Entry Member(proj2 Wr)(path_mapped _ _ _ _ M Site)Te Ke Ve
ltac:(change(w2n key+20<=dimword 64);lia)(preblock_query_covered (w_bs w) pl rows n (w_log w) bo arr builder (w_ts w) key 20 ltac:(unfold sourceBase in Lo;lia) ltac:(lia) Fit)Call Pre).
Qed.
End Qz1fd4.

Module Qz1fd5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1bd Qza0 Qz9b Qz45e Qzd81 Qz116e Qzebb Qza12.
Open Scope N_scope.
Import Qz12f8 Qzd8d Qze32 Qz12c Qzb.
Import Qzdff Qze6d Qz12fa Qze6a Qza0c Qz819 Qz96.
Import Qz1309 Qz1308.
Import Qz1fae Qz1301.
Import Qz848 Qz1faf Qzc45 Qz84d Qz847 Qzd7f Qz1a0.
Import alignment.
Import Qzf Qzd Qz1fb0 Qzf96 Qzf95 Qzf28 Qz1e Qze02 Qz96 Qzb Qz819 Qz257 Qz9c3 Qzc81 Qza0c Qz55b.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz89e Qzd78 Qzd79 Qzd7a Qzd7b Qzf0f Qz80c Qzd97 Qzc42 Qzc45.
Import Qz9a8 Qz1fb3.
Import Qzb0 Qzdf9 Qzdf8 Qzdf7 Qz505 Qzb1 Qza27 Qzd85 Qz11 Qz2c1 Qzc4 Qz1b8.
Section Commit.
Context {F:Type}(P:state 64 F->Prop)(addr:word 64).
Hypothesis Data:data_stable P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Local Lemma frame s t:state_frame t=state_frame s ->P s ->P t.
Proof. intros E;apply(Data s t (f_equal (@memory _ _)E)(f_equal (@globals _ _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)). Qed.
Local Lemma set_call s t val e1 e2:mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ en fin rv eq_refl E)as(u & Call & End).
exact(frame u t(eq_trans Exit(direct_return_frame _ _ _ _ End))(Put en u (Var Local(strlit "addr"))(Var Local(strlit "a")) val Me(frame s en Entry W)K Va Call)).
Qed.
Local Lemma destroy_returns s t ret:mapped s ->P s ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A Run.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & ClearRun & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A ClearRun)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(frame fin u Exit(Clear en fin v Me(frame s en Entry S)E))as U.
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ ClearRun);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
apply(frame z t(direct_return_frame _ _ _ _ End));exact(set_call u z (n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (mapped_preserved _ _ _ _ ClearRun M)U Ku eq_refl SetIt).
Qed.
Theorem commit_from_journal_and_clear s t val ret:mapped s ->P s ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_call s u val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
lazymatch goal with |- P ?fin=>apply(frame last fin eq_refl) end;apply(frame z last(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(frame fin z Exit(destroy_returns en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.

End Commit.
End Qz1fd5.

Module Qz1fd6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f Qz822.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz12c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf8 Qzdf7 Qzc7.
Import Qzd7f Qz156b.
Import Qz1fd3 Qz1fb3 Qz1309 Qz1308 Qzd7b.
Import Qz1fd4 Qzdf6 Qz1f82 Qz1fd5 Qze85 Qzd85 Qz1b8 Qza0 Qz12fa.
Import Qzd77.
Section CommitReplay.
Context {F:Type}(start:state 64 F) (pl rows n bo arr idx:word 64)(w:withdrawal_addresses)(builder:builder_region).
Local Definition group(s:state 64 F):=active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Local Definition P(s:state 64 F):=withdrawal_tables s bo arr idx w /\group s /\ordered_live_replay_block start s.
Local Lemma stable:data_stable P.
Proof.
intros s t Mem G D B (St & Gr & Live & O);split;[exact(withdrawal_tables_same bo arr idx w s t Mem G D B St)|split;[apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite Mem,G|exact D|exact B]|split]].
- apply(live_replay_block_transfer start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(slot_order_transfer s t);try now rewrite G.
+ intros bs off tab _ _ (Dom & Field);split;[now rewrite <-D|unfold gas_cell in *;now rewrite Mem in Field].
+ exact O.
Qed.
Local Lemma put s t e1 e2 key val:
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->P s ->eval s e1=Some(ValWord key) ->eval s e2=Some(ValWord val) ->
evaluate(withdrawal_write_call TransactionWrite e1 e2,s)=(None,t) ->P t.
Proof.
intros Log Lo Hi M (St & Gr & Own) E1 E2 Run.
split;[exact(withdraw_write_return s t bo arr idx w TransactionWrite e1 e2 key val M St Lo Hi E1 E2 Run)|split;[exact(withdraw_write_active_return s t bo arr idx w TransactionWrite e1 e2 key val pl rows n builder M St Gr Lo Hi E1 E2 Run)|]].
pose proof St as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wr & _).
assert(Dst:eval s(writer_field TransactionWrite)=Some(ValWord(w_wr w)))by(eapply withdrawal_field_value;[exact Ts|exact Wr]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field TransactionWrite;e1;e2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,E1,E2 in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>let fin:=match goal with |- ordered_live_replay_block _ ?fin=>fin end in exact(ordered_replay_frame start z fin eq_refl (withdrawal_jset_replay start en z bo arr idx w key val rv pl rows n builder M
(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl St) Gr Log Lo Hi eq_refl eq_refl eq_refl Body (ordered_replay_frame start s en eq_refl Own)))end.
Qed.
Theorem full_withdrawal_commit_replay s t key val ret:
w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->withdrawal_tables s bo arr idx w ->group s ->ordered_live_replay_block start s ->
has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start t.
Proof.
intros Log Lo Hi M St Gr Own Arg V Run.
assert(Empty:forall u z rv,mapped u ->P u ->evaluate(function_body guestFn_destroy_storage,u)=(Some(panSem.Return rv),z) ->P z).
{ intros u z rv Mu H Eval;pose proof(destroy_storage_empty_frame u z rv Mu(withdrawal_tables_empty _ _ _ _ _ (proj1 H)) Eval)as Same;injection Same as Mem G.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(stable u z Mem G D B H). }
exact(proj2(proj2(commit_from_journal_and_clear P key stable (fun u z e1 e2 v=>put u z e1 e2 key v Log Lo Hi) Empty s t val ret M (conj St(conj Gr Own))Arg V Run))).
Qed.
End CommitReplay.
End Qz1fd6.

Module Qz1fd7.
Import Qz1e3.
Import Qz1f84 Qzd77 Qz13fc.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz1f8f Qz1f86 Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1fd2 Qz1f90 Qz1fd6 Qz1309 Qz12fb Qz1308.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Theorem full_withdrawal_credit_replay input ctxt s0 k out entry s t bo arr idx w addr rv pl rows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out withdraw entry ->reached withdraw entry credit_body s ->
let layout:=ActiveLayout pl rows count builder in
withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Out Parent Site layout Input Log Order Lo HiKey Akey U P Run Own.
pose proof(reached_trans _ _ _ _ _ _ Parent Site)as All.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo All)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
pose proof(reached_trans _ _ _ _ _ _ Parent Next)as NextO.
clear Next;rename NextO into Next.

assert(Zs:(withdrawal_complete_tables_layout layout) z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout) input ctxt s0 k out _ z bo arr idx w addr 0 ret D Out (reached_trans _ _ _ _ _ _ Parent Enter) ((complete_tables_at_frame_layout layout) s _ _ _ _ _ eq_refl Input) Order Lo HiKey eq_refl U P Look).
apply N.le_0_l. }
lazymatch type of Look with evaluate(_,?en)=_=>pose proof(initialized_withdrawal_get_account input ctxt s0 k entry en z (w_bs w)pl rows count bo arr(w_ts w)(w_log w)builder addr ret D (reached_trans _ _ _ _ _ _ Out Parent) Enter U P (proj2 Input) ltac:(unfold sourceBase in Lo;lia) ltac:(lia) eq_refl Look (ordered_replay_frame start s en eq_refl Own))as Rz end.
pose proof((complete_tables_at_frame_layout layout) z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached output_init out after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached output_init out commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:fresh_allocation_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:(withdrawal_complete_tables_layout layout) mid bo arr idx w).
{ destruct Fm as(G & Old);apply(complete_tables_across_journal_layout layout b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- exact Logic.I. }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
assert(Rb:ordered_live_replay_block start b)by exact(ordered_replay_frame start z b eq_refl Rz).
destruct Fm as(Gl & Older);assert(Hn:heap_ptr_at mid(heap_next hp(n2w 56)))by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals b)(strlit "ws"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Bs0:FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Rmid:ordered_live_replay_block start mid).
{ apply(ordered_replay_layout_older start b mid hp H Dom Ws Bs0 Older Rb).
exact(live_replay_block_older start b mid hp _ H Hn ltac:(lia)(proj2 Range) Dom Byte Ws Bs0 Older(proj1 Rb)). }
pose proof((complete_tables_at_frame_layout layout) mid en bo arr idx w Entry Sm)as Sen.
apply(ordered_replay_frame start f t(eq_trans End(eq_trans Finish(eq_trans(direct_return_frame _ _ _ _ R)Exit)))).
exact(full_withdrawal_commit_replay start pl rows count bo arr idx w builder en f addr hp v Log Lo HiKey Me(proj1 Sen)(proj2 Sen)(ordered_replay_frame start mid en Entry Rmid)K Val Ev).
Qed.
End Qz1fd7.

Module Qz1fd8.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz1f8f Qz1f86 Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f90 Qz1f91 Qz1490 Qz8b Qz385 Qz22 Qz76 Qz1d1 Qz6a6 Qz5cd.
Import Qz1e3.
Local Lemma credit_call_clock {F} f args (s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Import Qz1fd7 Qz1309 Qz1308 Qz1f92.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Theorem withdrawal_row_credit_replay input ctxt s0 k out entry s t bo arr idx w rows j count pl envrows n builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out withdraw entry ->reached withdraw entry withdraw_credit_call s ->
let layout:=ActiveLayout pl envrows n builder in
withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
evaluate(withdraw_credit_call,s)=(None,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Out Parent Site layout State Log Order Lo Size Active Row U P Run Own.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out (reached_trans _ _ _ _ _ _ Parent Site)))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached withdraw entry credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
lazymatch goal with |- ordered_live_replay_block _ ?fin=>apply(ordered_replay_frame start z fin eq_refl) end.
exact(full_withdrawal_credit_replay input ctxt s0 k out entry en z bo arr idx w addr v pl envrows n builder D Out Parent Path
((complete_tables_at_frame_layout layout) s en bo arr idx w eq_refl State)Log Order Begin End eq_refl U P Body(ordered_replay_frame start s en eq_refl Own)).
Qed.
End Qz1fd8.

Module Qz1fd9.
Import Qz1e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz10e6 Qz10e3 Qzcf0 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz30f Qz1029 Qz2ef Qz1e Qz87e Qz87a Qz7ca Qz7cd Qz3d0 Qz432 Qz3c6 Qz1a0 Qz5d5 Qz5d6 Qz7b4 Qz248 Qz7f8 Qza0 Qz45e Qz9ab Qz1e2 Qz45f Qz26 Qz7ad Qz469 Qz464 Qzaf Qz9b Qz7d2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz12fb Qz12fa Qz257 Qz9c3 Qzd0c Qz9af Qz3d0 Qz10e7.
Local Abbreviation decode:=(function_body guestFn_decode_transaction).
Import Qz12fc Qz12ff Qz10f0 Qz12dc Qz12fd Qz12fe Qz12f2 Qz12f3 Qz61d.
Import Qz1300 Qz130a Qz1308 Qz1309 Qz2e9.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Import Qz7f7 Qz1307 Qzb.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Definition withdrawal_balance_calls f := bool_decide(f=strlit "create_ether" \/ f=strlit "incorporate_tx_into_block").
Local Definition allowed f := bool_decide(f=strlit "state_fresh_tx") || returning_frame_reader 8 f || withdrawal_balance_calls f.
Local Definition journal (p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.



Lemma journal_ordered_layout {F}(start s t:state 64 F)e r:
evaluate(Assign Global(strlit "journal_n")e,s)=(r,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros E Own;destruct Own as [Live Order];pose proof Live as (hp & ws & lo & hi & bs & storage & Ptr & Bound & _).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as <- <-;try exact(conj Live Order).
lazymatch goal with |- ordered_live_replay_block _ ?fin =>
apply(ordered_replay_layout_older start s fin hp Ptr eq_refl);try reflexivity;try exact(conj Live Order);
apply(live_replay_block_older start s fin hp hp Ptr);try reflexivity;try exact Bound;try exact Live end.
all: try (unfold heap_ptr_at in *;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all: try (cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all: try (intros;reflexivity).
all: match goal with |- ?G => idtac G end.
Qed.
End Qz1fd9.

Module Qz1fda.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz1f8f Qz1f86 Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f90 Qz1f91 Qz1490 Qz8b Qz385 Qz22 Qz76 Qz1d1 Qz6a6 Qz5cd.
Import Qz1e3.
Import Qz1f92 Qz1fd8 Qz1fd9 Qz1308 Qz12fa Qz1309.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Theorem withdrawal_iteration_replay input ctxt s0 k out entry s t bo arr idx w rows j n pl envrows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out withdraw entry ->reached withdraw entry withdrawal_iteration s ->
let layout:=ActiveLayout pl envrows count builder in
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
evaluate(withdrawal_iteration,s)=(None,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Out Parent Site layout W Log Order Lo Span Live Rows Iw U P Run Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?entry_state)=_=>set(b:=entry_state)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out (reached_trans _ _ _ _ _ _ Parent A2)))).
destruct(normal_arithmetic_bind _ _ _ _ _ _ (strlit "u256_mul") _ _ (proj1 Mb) ltac:(vm_compute;reflexivity) A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(seq_done _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:has_word en(strlit "w")(indexed_word rows(n2w j)44)).
{ unfold has_word;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout) en bo arr idx w)by(exact((complete_tables_same_layout layout) bo arr idx w b en Mem G Dom Byte ((complete_tables_at_frame_layout layout) s b _ _ _ _ eq_refl W))).
assert(At:reached withdraw entry withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(E:ordered_live_replay_block start en).
{ destruct(ordered_replay_frame start s b eq_refl Own)as(Lb & Ob);split.
- apply(live_replay_block_transfer start b en Mem Dom Byte);[intros;now rewrite G|exact Lb].
- apply(slot_order_transfer b en);try now rewrite G.
+ intros bs off tab _ _ (H & V);split;[now rewrite <-Dom|unfold gas_cell in *;now rewrite Mem in V].
+ exact Ob. }
pose proof(withdrawal_row_credit_replay input ctxt s0 k out entry en mid bo arr idx w rows j n pl envrows count builder D Out Parent At We Log Order Lo Span Live R U P Credit E)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(journal_ordered_layout start mid after _ _ Clear Mid)as Cl.
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
eapply (ordered_replay_frame start z);[reflexivity|]. exact(ordered_replay_frame start last _ Exit(ordered_replay_frame start after last F Cl)).
Qed.
End Qz1fda.

Module Qz1fdb.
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
Import Qz10b6 Qz505 Qz2c1 Qzd Qzdf2 Qzb Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10b7 Qz1f8f Qz1f86 Qz1f80 Qz1f7e Qz156b Qzdef Qzd8a Qzd89 Qz7ca Qz15 Qz1dd Qz2be Qz26 Qzc7 Qzdf7 Qz12c Qz96 Qzc4 Qzdee Qzdf9 Qzdf8 Qz9d Qza27.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f90 Qz1f91 Qz1490 Qz8b Qz385 Qz22 Qz76 Qz1d1 Qz6a6 Qz5cd.
Import Qz1e3.
Import Qz1f92 Qz1fda Qz1309 Qz1308.
Local Abbreviation withdraw := (function_body guestFn_process_withdrawals).
Theorem withdrawal_loop_replay input ctxt s0 k out entry bo arr idx w rows n pl envrows count builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out withdraw entry ->let layout:=ActiveLayout pl envrows count builder in
w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
forall s t j,reached withdraw entry (While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Out Parent layout Log Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Own;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;exact Own].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout layout input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n 0 D Out (reached_trans _ _ _ _ _ _ Parent Here) ((complete_tables_at_frame_layout layout) s _ _ _ _ _ eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
pose proof(withdrawal_iteration_replay input ctxt s0 k out entry (dec_clock s) mid bo arr idx w rows j n pl envrows count builder D Out Parent Here ((complete_tables_at_frame_layout layout) s _ _ _ _ _ eq_refl W) Log Order Lo Size Live Rows Iw U P Body (ordered_replay_frame start s (dec_clock s) eq_refl Own))as Kept.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH (clock mid)L mid eq_refl t (j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia) Run Kept).
Qed.
End Qz1fdb.

Module Qz1fdc.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz15 Qzd Qz1d0 Qzd89 Qz1519 Qz1517.
Open Scope N_scope.

Theorem initialized_withdrawal_log_after_block input ctxt s0 k entry p s bo arr idx w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_withdrawals)entry ->
reached (function_body guestFn_process_withdrawals)entry p s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w).
Proof.
intros D start Root Site Tables.
destruct(withdrawal_key_at_merge s bo arr idx w Tables
(initialized_withdrawal_key_address input ctxt s0 k entry p s D Root Site))as(Key & Above & _).
rewrite <-Key in Above.
destruct Tables as(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ahead & _);lia.
Qed.
End Qz1fdc.

Module Qz1fdd.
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
Import Qz45e Qz9f8.
Import Qz9d9 Qz3d0 Qzaf Qz2e9 Qz9af Qz257 Qz30c Qz7ca Qz7cd Qz248 Qz469 Qz464 Qz7ad.
Import Qza03.
Import Qz9ca Qz818 Qz5bd.
Import Qz1dd Qz1e3 Qz19f Qz81f Qzaf9 Qz9cb Qz350.
Import Qzafa.
Import words.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz1c0 Qz7e9 Qz7e7 Qz5bd.
Import Qzafb.
Import Qz9d9 Qzd0d Qzd11 Qz9cd Qz989 Qz257.
Import Qzd0c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qza02 Qz45e.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s /\be t=be s /\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:
block_prefix_frame s t hp ->w2n limit<=w2n hp ->sponge_block_table s limit ->sponge_block_table t limit.
Proof.
intros(G & Dom & End & Mem) Fit L;apply(sponge_block_table_frame s t limit limit L (N.le_refl _) G Dom).
intros a Low High;apply Mem;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia].
Qed.
Import Qz130a Qz1309 Qz1308.
Theorem reached_fresh_call_ordered_layout {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start Qz9ab.fresh_tx_call s ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
evaluate(Qz9ab.fresh_tx_call,s)=(None,t) ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros M B Site U P Run Own;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena fresh_tx_site start s Qz9ab.fresh_tx_call 0 (proj1 fresh_call_visible) fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & Look & Exec & _ & ->).
change(Some []=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>lazymatch goal with |- ordered_live_replay_block _ ?fin =>
exact(ordered_replay_frame start z fin eq_refl (fresh_ordered_layout start en z v Ms Arenas Exec (ordered_replay_frame start s en eq_refl Own)))end end.
Qed.
End Qz1fdd.

Module Qz1fde.
Import Qz1517 Qz1519.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Import Qz14b5.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qzd09 Qzd08 Qzd0b Qzd15 Qzd14 Qz9ab Qz30c Qz7ca Qz9af Qz84f Qz1dd Qz15 Qz45f.
Import Qzd16 Qzd6a Qzd6f Qzd39 Qzd3c Qz96.
Import Qzd71 Qzd6e Qzd6c Qzd84 Qzd86 Qz9ca Qz848 Qz847 Qz89e Qz3c6.
Import Qzd87 Qzc42 Qzd88 Qza0c Qza12.
Import Qzd89 Qzd75 Qzd69 Qz5cc Qz257.
Import Qzd8a Qz80b.
Import Qzdee.
Import Qzdef Qzdf0 Qzdf4 Qz2ef.
Import Qzdf5 Qzdf7 Qzc7 Qzc4 Qz12c.
Import Qzdf8 Qz822 Qz11.
Import Qzdf9 Qzd85 Qzdf6 Qz505 Qza1 Qzb1 Qza27.
Import Qzdfa Qzd0f Qz9cc Qza14 Qz1e3 Qz9aa.
Import Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qzd67.
Import SourceSemantics.
Import Qz9f8.
Import Qzdfb Qz1484 Qz1485 Qz2be Qz26.
Local Opaque guestAst guest_table.
Import Qz1486 Qz1487 Qzafe Qzc41.
Import Qzdf1 Qza2d Qz19d Qz197 Qz8a Qz2c1 Qz1b8 Qzfe Qz13b Qz822.

Import Qz2c1 Qz19d Qz9b.
Import Qz10b6 Qza27 Qzc41 Qza0 Qz505 Qzdf2 Qzd6a Qz1488 Qz148b Qzb0 Qz1d0 Qz351 Qzd39.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz148c Qz148d Qz148e Qz9d.
Import Qz9c9 Qz148f Qz8b Qz6a6 Qzc4 Qz1d1.
Import alist.
Import Qz1490 Qz1491 Qz385 Qz22 Qz76.
Import Qz1492.
Import Qz5cd Qz99 Qz1493 Qzdea Qzd14 Qz9d9.
Import Qzd5b.
Import Qz14a4 Qz1f93 Qzd37.
Import Qz1f94 Qz1f92 Qz1453 Qz1f86.
Import Qz151a Qz13fa Qz1f80 Qzd7f Qzd78.

Import Qz14bb Qz1459 Qzd77.

Import Qz157a Qz150a Qz1f98 Qz1f8a Qz1564 Qz14d4 Qz1509 Qz14ff Qz1532 Qz1455 Qzd5e Qza01.
Import Qz1fcf Qz1fdb Qz1fdc Qz1fdd Qz1309 Qz1308 Qz1fab Qzebb Qz8a6.
Theorem withdrawal_body_catalog_replay input ctxt s0 k out s t bo arr idx pl rows n bs rv cell hp directory parts records zones keybuf floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_process_withdrawals)s ->
journal_output_state s bo arr idx ->withdrawal_inputs s pl rows n bs ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
evaluate(function_body guestFn_process_withdrawals,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord cell) ->
indexed_block_tables s bs pl rows n bo arr ->
catalog_directory s hp directory parts records zones ->block_catalog_views s hp bs parts records zones ->
catalog_address_floor directory records zones floor ->w2n arr+128<=floor<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
catalog_protected_region parts records zones bs 80 ->
catalog_protected_region parts records zones cell 8 ->
catalog_protected_region parts records zones keybuf 64 ->
catalog_protected_region parts records zones (block_key_address bs)52 ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros D start Out Site O (Pl & Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) U P Run Wcell
InputIndex Dir Views HeapFloor FloorRange BufName SkEnd BRegion CellRegion BufRegion SkRegion Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(returning_sequence Qz9ab.fresh_tx_call _ s t rv eq_refl Run)as(mid & New & Rest).
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|apply seq_left_run]).
pose proof Own as((oldhp & ws & lo & hi & base0 & storage & Old & Layout) & Ord).
pose proof Layout as(_ & _ & Above & BefWs & _ & Ws & Registry & Base0 & _ & _ & Storage & _).
rewrite Wcell in Ws;injection Ws as <-. rewrite Bs in Base0;injection Base0 as <-.
destruct(Ord _ _ _ Wcell Bs Storage)as(CellEnd & _).
assert(Front:w2n sponge_frontier<=w2n cell)by lia.
pose proof(reached_fresh_call_ordered_layout start s mid M Base Fresh U P New Own)as NewReplay.
destruct(fresh_passive_withdrawal_state start s mid 0 bo arr idx M Base Fresh U P (N.le_0_l _) New O)as(w & suffix & stop & W & Passive).
destruct(fresh_call_block_frame start s mid 0 M Base Fresh U P (N.le_0_l _) New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & Sk & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
assert(Field:forall off,off<=56 ->gas_cell mid pl off=gas_cell s pl off).
{ intros off Bound;unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:has_word mid(strlit "pl")pl)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ New);exact Pl).
assert(At:reached (function_body guestFn_process_withdrawals) s (match function_body guestFn_process_withdrawals with Seq _ q=>q|_=>Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt & z & ReadN & A1 & E1 & ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm (eq_trans(Field 56 ltac:(lia))Nslot) ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr & y & ReadP & A2 & E2 & ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply bind_other;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot) ReadP)as -> end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i & x & [= <-] & A3 & E3 & ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(byte_flow_sound (While withdrawal_guard withdrawal_iteration) eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.

assert(BodyLoop:reached (function_body guestFn_process_withdrawals)s (While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(tables_at_frame mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:has_word b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply bind_same|apply bind_other;[discriminate|]]).
assert(Rw:has_word b(strlit "wd")rows)by(unfold b;apply bind_other;[discriminate|apply bind_same]).
assert(We:withdrawal_complete_tables suffix stop en bo arr idx w).
{ apply(withdrawal_loop_complete suffix stop input ctxt s0 k out bo arr idx w rows (w2n n) 0 D Out (withdrawal_block_before_output input ctxt s0 k out _ b bo arr idx w D Out Here Wb) Rlow ltac:(rewrite Eq in Rend;exact Rend) Nlim U P b en 0 Here (conj Wb Passive) Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop).
apply N.le_0_l. }
destruct(returning_sequence withdrawal_merge _ en x rv eq_refl Tail)as(fin & Merge & Done).
assert(Before:w2n cell+8<=w2n(w_bs w))by(now rewrite <-Eq).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(withdrawal_block_before_output input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(WordBefore:w2n cell+8<=w2n bs)by(rewrite Eq;exact Before).
destruct(fresh_call_catalog_indexed_tables start s mid 0 bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P (N.le_0_l _) New Src Bs InputIndex Dir Views HeapFloor (proj2 FloorRange) BufName WordBefore SkEnd BRegion CellRegion BufRegion SkRegion)
as(tx & log & Start & J0 & Align & ArrB & Fit & Group & Catalog).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof W as(h0 & aa & dd & ee & _ & _ & _ & _ & Jw & _ & _ & Tw & _).
rewrite Tw in Ts0;injection Ts0 as <-.
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(run_keeps_key _ _ Fixed (_,s)(path_code _ _ (proj1 M) _ _ Fresh)(eq_refl:keeps_key(strlit "journal") after_init_name Qz9ab.fresh_tx_call=true) _ _ New);exact J0).
rewrite Jw in J1;injection J1 as <-.
rewrite Eq in Group,Catalog,SkEnd.
assert(MidIndex:active_builder_index mid (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top & more & rs & zs & _ & _ & I & _).
exact(separated_builder_index_active mid (w_bs w) pl rows n bo arr (w_ts w) (w_log w) (BuilderKeyBuffer keybuf) keybuf more rs zs I). }
assert(Initial:withdrawal_complete_catalog b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(catalog_commit_at_frame bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LogEnd & OutEnd & ArrBeforeTx & _).
assert(Complete:withdrawal_complete_catalog en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(withdrawal_loop_catalog bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia) Before Fit ltac:(lia) ltac:(lia)
input ctxt s0 k out rows (w2n n) 0 D Out Order Rlow ltac:(now rewrite <-Eq) Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply bind_same) Nw ltac:(lia) Loop (N.le_0_l _)). }
assert(MergeSite:reached(function_body guestFn_process_withdrawals)s withdrawal_merge en)
by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(MergeKey:FLOOKUP(globals en)builder_key=Some(ValWord keybuf))
by(rewrite(withdrawal_reached_builder_key s en _ (path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out Site)) MergeSite);exact BufName).
pose proof(proj2 We)as(_ & _ & _ & Source & _).
destruct(withdrawal_code_read_pins en w suffix stop Source)as(pins & Offsets & Pin).
destruct(withdrawal_nibble_bindings input ctxt s0 k s _ en D (reached_trans _ _ _ _ _ _ Out Site) MergeSite)as(nib & Nib & Nib0).
pose proof Registry as(_ & _ & _ & Nibble & _);specialize(Nibble nib Nib0).
pose proof(initialized_withdrawal_log_after_block input ctxt s0 k s _ b bo arr idx w D (reached_trans _ _ _ _ _ _ Out Site) BodyLoop Wb)as LogBound.
assert(Replay:ordered_live_replay_block start en).
{ refine(withdrawal_loop_replay input ctxt s0 k out s bo arr idx w rows (w2n n) pl rows n (BuilderKeyBuffer keybuf) D Out Site LogBound Order Rlow _ Nlim U P b en 0 BodyLoop (conj Wb Group) Rw _ Nw (N.le_0_l _) Loop (ordered_replay_frame start mid b eq_refl NewReplay)).
- now rewrite <-Eq.
- unfold b;apply bind_same. }
assert(KeyLower:w2n(w_bs w)+80<=w2n(block_key_address(w_bs w))).
{ destruct(withdrawal_key_at_merge en bo arr idx w (proj1 We) (initialized_withdrawal_key_address input ctxt s0 k s _ en D (reached_trans _ _ _ _ _ _ Out Site) MergeSite))as(_ & K & _);exact K. }
pose proof(catalog_account_scan_replay input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nib directory floor
D (reached_trans _ _ _ _ _ _ Out Site) MergeSite (proj1 We) MergeKey ArrB Align Fit Front Before Nib ltac:(lia) Offsets U P Merge
(proj1(proj2(proj1 Complete))) Pin (proj2 Complete) ltac:(lia) ltac:(lia) ltac:(lia) Replay)as After.
eapply (ordered_replay_frame start x);[reflexivity|].
exact(ordered_replay_frame start fin x (direct_return_frame _ _ _ _ Done) After).
Qed.
End Qz1fde.

Module Qz1fdf.
Import Qz1e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz10e6 Qz10e3 Qzcf0 Qz15 Qzf Qzd Qz1d0 Qz1dd Qz30f Qz1029 Qz2ef Qz1e Qz87e Qz87a Qz7ca Qz7cd Qz3d0 Qz432 Qz3c6 Qz1a0 Qz5d5 Qz5d6 Qz7b4 Qz248 Qz7f8 Qza0 Qz45e Qz9ab Qz1e2 Qz45f Qz26 Qz7ad Qz469 Qz464 Qzaf Qz9b Qz7d2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz12fb Qz12fa Qz257 Qz9c3 Qzd0c Qz9af Qz3d0 Qz10e7.
Local Abbreviation decode:=(function_body guestFn_decode_transaction).
Import Qz12fc Qz12ff Qz10f0 Qz12dc Qz12fd Qz12fe Qz12f2 Qz12f3 Qz61d.
Import Qz1300 Qz130a Qz1308 Qz1309 Qz2e9.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(function_body guestFn_track_ancestor_access).
Import Qzb Qz342 Qz350 Qzd37 Qzdf2 Qza0.
Import extra.
Import finite_map.
Example withdrawal_unique_call:
guest_sites (Qz350.invokes_name(strlit "process_withdrawals"))Qz15.entry_call=[withdrawal_stmt].
Proof. vm_compute;reflexivity. Qed.
Theorem reached_withdrawal_call {F}(start caller:state 64 F)site args body ls rt pl:
code start=guest_table ->reached Qz15.entry_call start site caller ->
calls_here site(strlit "process_withdrawals")args ->entry_call caller(strlit "process_withdrawals")args body ls rt ->
has_word caller(strlit "pl")pl ->
site=withdrawal_stmt /\args=[Var Local(strlit "pl")] /\body=function_body guestFn_process_withdrawals /\
has_word(set_locals ls(dec_clock caller))(strlit "pl")pl.
Proof.
intros C At Here Enter Pl.
assert(Hit:Qz350.invokes_name(strlit "process_withdrawals")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as(-> & ->);reflexivity. }
pose proof(reached_selected _ _ _ _ _ C At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]].
change(strlit "process_withdrawals"=strlit "process_withdrawals" /\[Var Local(strlit "pl")]=args)in Here.
destruct Here as(_ & <-). destruct Enter as(vs & Args & Found & Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Pl;rewrite Pl in Args;injection Args as <-.
rewrite(path_code _ _ C _ _ At)in Found.
assert(Fn:FLOOKUP guest_table(strlit "process_withdrawals")=Some([(strlit "pl",One)],(function_body guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Found)as(m & E & Arg & ->);injection E as <-.
exact(conj eq_refl(conj eq_refl(conj eq_refl Arg))).
Qed.
End Qz1fdf.

Module Qz1fe0.
Import Qz12dc.
Import Qz150a Qz1459 Qz14d4 Qz14ff Qz1509 Qza01 Qzd6c Qz14f9 Qz150b Qz9d9 Qz1a0 Qz3c6.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz7ca Qza14 Qz9c9 Qzc7 Qz45f Qzd37 Qz2be Qz1e3 Qz26 Qz2ef Qza0.
Import Qz14b5.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz14a4 Qzd5b Qzd89 Qzd71 Qz9f1.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import Qz10d5 Qz1750.
Import Qz1751 Qz1fde Qz1309 Qz1308.
Import Qz1fdf Qz130b Qz12f2 Qzcf0 Qz30f Qz1029.
Definition remaining_after_withdrawals f:=other_ordered_block_call f && negb(bool_decide(f=strlit "process_withdrawals")).
Theorem catalog_closes_withdrawal_writer input ctxt s0 k b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
reached Qz15.entry_call start beacon_call_site b ->
(forall s ws,lreach beacon_call_site b withdrawal_stmt s ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
ordered_live_replay_block start s ->withdrawal_entry_catalog s ws) ->
lexical_frame_calls beacon_call_site b (ordered_live_replay_block start)remaining_after_withdrawals ->
lexical_frame_calls beacon_call_site b (ordered_live_replay_block start)other_ordered_block_call.
Proof.
intros D start U P Outer Supply Other site caller f args body ls rt Here Calls Mark Enter z v Body Own.
destruct(classical_dec(f=strlit "process_withdrawals"))as[->|Diff].
2:{ refine(Other site caller f args body ls rt Here Calls _ Enter z v Body Own);unfold remaining_after_withdrawals;rewrite Mark;destruct(bool_decide(f=strlit "process_withdrawals"))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Here))as At.
assert(Is:site=withdrawal_stmt).
{ assert(Hit:Qz350.invokes_name(strlit "process_withdrawals")site=true)
by(destruct site;cbn[calls_here]in Calls;try contradiction;destruct Calls as(-> & ->);reflexivity).
pose proof(Qz342.reached_selected _ _ _ _ _ (proj1 M) At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]];reflexivity. }
subst site;pose proof(ordered_replay_frame start(state_frame caller)caller eq_refl Own)as Pre.
pose proof Pre as((upper & cell & lo & hi & base & row & Old & Layout) & _).
pose proof Layout as(_ & _ & _ & _ & _ & Ws & _).
destruct(Supply caller cell Here Ws Pre)as(bo & arr & idx & pl & rows & n & bs & Journal & (Pl & Fields) & Index &
hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
destruct(reached_withdrawal_call start caller withdrawal_stmt args body ls rt pl (proj1 M) At Calls Enter Pl)as(_ & Args & -> & Arg).
destruct(observed_block_allocation withdrawal_call_site withdrawal_stmt start caller 0 withdrawal_after_block_record M (declaration_base _ _ _ D) U P At (N.le_0_l _))as(b0 & out & _ & Out & _ & CallSite).
set(en:=set_locals ls(dec_clock caller)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ CallSite Calls Enter)as Visit.
assert(Input:Qzd5b.withdrawal_inputs en pl rows n bs)by(split;[exact Arg|exact Fields]).
assert(Same:state_frame en=state_frame caller)by(reflexivity).
pose proof(catalog_directory_same_frame caller en hp directory parts records zones Same Dir)as E.
assert(Older:older_words caller en hp)by(unfold older_words;intros a _ _;reflexivity).
assert(Header:88<=w2n bs /\w2n bs+80<=w2n hp).
{ pose proof Fields as(_ & PlBase & PlEnd & _).
pose proof(proj1 Block)as(base1 & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir))) base1 len R)as(_ & _ & Top).
lia. }
pose proof(older_block_catalog_views caller en hp hp bs (N.le_refl _) eq_refl eq_refl Older Header eq_refl
pl rows n bo arr parts records zones (proj1 Dir) Index Views)as V.
pose proof(older_indexed_block_tables caller en hp hp bs (N.le_refl _) eq_refl eq_refl Older Header eq_refl
pl rows n bo arr (proj1 Dir) (proj1 E) eq_refl eq_refl Index)as I.
apply(ordered_replay_frame start z(state_frame z)eq_refl).
exact(withdrawal_body_catalog_replay input ctxt s0 k out en z bo arr idx pl rows n bs v cell hp directory parts records zones keybuf floor
D Out Visit Journal Input U P Body Ws I E V Address Floor Buf KeyEnd Block Cell Buffer KeyReg
(ordered_replay_frame start caller en Same Pre)).
Qed.
End Qz1fe0.

Module Qz1fe1.
Import Qz1e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1029 Qz1e Qza0 Qzcf0 Qzd37 Qzcfb Qzcf9 Qzcfa Qz102a Qz1038 Qz2e3 Qz822 Qz1e3 Qza1 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation withdraw_name := (strlit "process_withdrawals").
Local Abbreviation sys_name := (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody := (function_body guestFn_process_unchecked_system_transaction).
Lemma seq_before_withdrawal_call {F}(s caller:state 64 F)a q:
allcalls withdraw_name a=[] ->lreach(Seq a q)s withdrawal_stmt caller ->
exists mid,evaluate(a,s)=(None,mid) /\lreach q mid withdrawal_stmt caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad & _)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(allcalls_reach withdraw_name a s withdrawal_stmt caller [Var Local(strlit "pl")] Left (conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.

Definition returned_system_call {F} root(start s t:state 64 F):=
exists en z v,reached root start sysbody en /\state_frame en=state_frame s /\
evaluate(sysbody,en)=(Some(panSem.Return v),z) /\state_frame t=state_frame z.
Lemma withdrawal_system_prefix {F} root(start s caller:state 64 F) args tail:
let site:=Seq(panLang.Call(Some(None,None))sys_name args)tail in
code start=guest_table ->reached root start site s ->lreach site s withdrawal_stmt caller ->
exists t,evaluate(panLang.Call(Some(None,None))sys_name args,s)=(None,t) /\returned_system_call root start s t /\ locals t=locals s /\reached root start tail t /\lreach tail t withdrawal_stmt caller.
Proof.
intros site C At Path.
destruct(seq_before_withdrawal_call s caller (panLang.Call(Some(None,None))sys_name args) tail eq_refl Path)as(t & Run & Rest).
destruct(returning_local_call s t None sys_name args Run)as(body & ls & rt & v & z & Enter & Eval & Exit & Loc).
assert(Fn:FLOOKUP guest_table sys_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Found)as ->.
exists t;split;[exact Run|split].
- exists(set_locals ls(dec_clock s)),z,v;split;[|exact(conj eq_refl(conj Eval Exit))].
eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|apply called_run with(rt:=rt);exact Enter].
- split;[exact Loc|split;[eapply reached_child;[exact At|apply seq_right_run;exact Run]|exact Rest]].
Qed.
End Qz1fe1.

Module Qz1fe2.
Import Qz1e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1029 Qz1e Qza0 Qzcf0 Qzd37 Qzcfb Qzcf9 Qzcfa Qz102a Qz1038 Qz2e3 Qz822 Qz1e3 Qza1 Qz1e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation withdraw_name := (strlit "process_withdrawals").
Local Abbreviation sys_name := (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody := (function_body guestFn_process_unchecked_system_transaction).
Import Qz953 Qza2 Qz1fe1 Qz11.
Theorem beacon_path_before_withdrawals {F}(start b caller:state 64 F):
mapped start ->reached Qz15.entry_call start beacon_call_site b ->
lreach beacon_call_site b withdrawal_stmt caller ->
exists a h v,evaluate(beacon_call,b)=(None,a) /\returned_system_call Qz15.entry_call start b a /\locals a=locals b /\
reached Qz15.entry_call start after_beacon a /\
reached Qz15.entry_call start history_call_site h /\
memory h=memory a /\globals h=globals a /\memaddrs h=memaddrs a /\be h=be a /\
FLOOKUP(locals h)(strlit "pl")=FLOOKUP(locals a)(strlit "pl") /\
evaluate(history_call,h)=(None,v) /\returned_system_call Qz15.entry_call start h v /\locals v=locals h /\
reached Qz15.entry_call start after_history v /\lreach after_history v withdrawal_stmt caller.
Proof.
intros M Outer Path.
destruct(withdrawal_system_prefix Qz15.entry_call start b caller beacon_args after_beacon (proj1 M) Outer Path)
as(a & Beacon & First & L & At & Rest).
destruct history_prefix_shape as(Shape & _ & Pure);rewrite Shape in Rest.
destruct(lreach_first _ _ _ _ Rest)as[(Bad & _)|(q & m & Edge & R)];[discriminate Bad|].
inversion Edge;subst.
lazymatch type of R with lreach _ ?st _ _=>set(u:=st)in * end.
destruct(seq_before_withdrawal_call u caller choose_history_hash history_call_site eq_refl R)as(h & Hash & Later).
assert(Cs:code u=guest_table)by exact(path_code _ _ (proj1 M) _ _ At).
destruct(evaluate_invariants _ _ _ _ Hash)as(D & _ & Byte & _).
pose proof(read_only_sound _ (@no_reads_sound F) _ Pure u h None Cs Hash)as MG.
assert(HAt:reached Qz15.entry_call start history_call_site h).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite Shape;apply lchild_child;exact Edge]|apply seq_right_run;exact Hash]. }
destruct(withdrawal_system_prefix Qz15.entry_call start h caller history_args after_history (proj1 M) HAt Later)
as(v & History & Second & Lv & Last & Visit).
exists a,h,v;split;[exact Beacon|];refine(conj First(conj L(conj At(conj HAt(conj(f_equal fst MG)(conj(f_equal snd MG)(conj D(conj Byte(conj _ (conj History(conj Second(conj Lv(conj Last Visit))))))))))))).
rewrite(keeps_local_sound(strlit "pl")(choose_history_hash,u)eq_refl _ _ Hash(or_introl eq_refl));unfold u;cbn[set_var set_locals locals];try reflexivity;try now rewrite FLOOKUP_UPDATE.
Qed.
End Qz1fe2.

Module Qz1fe3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qz150d Qz1751 Qzd5b Qzd37 Qzd35 Qz208 Qz1e2 Qz953 Qz12c Qz1a0 Qz96 Qzb Qz2ef Qz1e Qz15 Qzf Qzd Qz1dd Qz1d0 Qz1e3 Qz30c Qz7ca Qza14 Qza16 Qzd71 Qzd39 Qz432.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz1752 Qz102a Qz1038 Qz1029 Qz30f.
Local Abbreviation withdraw_name := (strlit "process_withdrawals").
Local Abbreviation operand := ([Var Local(strlit "pl")]).
Lemma withdrawal_seq_right {F}(s caller:state 64 F)a q:
allcalls withdraw_name a=[] ->lreach(Seq a q)s withdrawal_stmt caller ->
exists mid,evaluate(a,s)=(None,mid) /\lreach q mid withdrawal_stmt caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad & _)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(allcalls_reach withdraw_name a s withdrawal_stmt caller operand Left (conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.

Lemma withdrawal_tail_preserves_catalog {F}(s caller:state 64 F)bo arr pl rows n bs cell:
mapped s ->lreach tx_loop_tail s withdrawal_stmt caller ->
has_word s(strlit "pl")pl ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
withdrawal_entry_catalog caller cell.
Proof.
intros M R Pl State;set(wsite:=Seq withdrawal_stmt(Seq panLang.Skip request_site)).
destruct(withdrawal_seq_right s caller balance_index_write (Seq panLang.Skip wsite) eq_refl R)as(u & Run & Rest).
destruct(withdrawal_seq_right u caller panLang.Skip wsite eq_refl Rest)as(v & Sk & Last);rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(lreach_seq _ _ _ _ _ Last)as[(Bad & _)|[Left|(post & Do & Right)]];[discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & <-)|(q & m & Edge & _)];[|inversion Edge].
apply(withdrawal_catalog_with_payload caller bo arr pl rows n bs cell).
+ exact(eq_trans(keeps_local_sound(strlit "pl")(balance_index_write,s)eq_refl _ _ Run(or_introl eq_refl)) Pl).
+ exact(balance_index_keeps_withdrawal_catalog s caller bo arr pl rows n bs cell M Run State).
- pose proof(allcalls_reach withdraw_name _ _ _ _ operand Right (conj eq_refl eq_refl))as Bad.
change(List.In (operand:list(exp 64)) [])in Bad;contradiction.
Qed.

Theorem completed_transactions_supply_catalog {F}(start entry caller:state 64 F)bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->
(forall en last v,reached Qz15.entry_call start tx_body en ->evaluate(tx_body,en)=(Some(panSem.Return v),last) ->
prior_withdrawal_catalog en bo arr pl rows n bs cell ->prior_withdrawal_catalog last bo arr pl rows n bs cell) ->
reached Qz15.entry_call start(Seq tx_loop tx_loop_tail)entry ->lreach(Seq tx_loop tx_loop_tail)entry withdrawal_stmt caller ->
has_word entry(strlit "pl")pl ->prior_withdrawal_catalog entry bo arr pl rows n bs cell ->withdrawal_entry_catalog caller cell.
Proof.
intros M Base U P Tx Path R Pl Catalog.
destruct(withdrawal_seq_right entry caller tx_loop tx_loop_tail eq_refl R)as(fin & Run & Tail).
assert(Loop:reached Qz15.entry_call start tx_loop entry)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(End:reached Qz15.entry_call start tx_loop_tail fin)by(eapply reached_child;[exact Path|apply seq_right_run;exact Run]).
apply(withdrawal_tail_preserves_catalog fin caller bo arr pl rows n bs cell(path_mapped _ _ _ _ M End) Tail).
- exact(eq_trans(keeps_local_sound(strlit "pl")(tx_loop,entry)eq_refl _ _ Run(or_introl eq_refl)) Pl).
- refine(transaction_loop_withdrawal_catalog start entry fin 0 bo arr pl rows n bs cell M Base U P _ Loop Run(N.le_0_l _) Catalog).
intros x z val Site Do _;exact(Tx x z val Site Do).
Qed.
End Qz1fe3.

Module Qz1fe4.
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

Import Qz1fe3 Qz1753 Qz102a Qz1029.
Theorem after_history_catalog_at_call {F}(start s caller:state 64 F) bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->
(forall en last v,reached Qz15.entry_call start tx_body en ->
evaluate(tx_body,en)=(Some(panSem.Return v),last) ->
prior_withdrawal_catalog en bo arr pl rows n bs cell ->prior_withdrawal_catalog last bo arr pl rows n bs cell) ->
reached Qz15.entry_call start after_history s ->lreach after_history s withdrawal_stmt caller ->
has_word s(strlit "pl")pl ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
withdrawal_entry_catalog caller cell.
Proof.
intros M B U P Tx At R Payload Catalog.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(withdrawal_seq_right s caller panLang.Skip _ eq_refl R)as(u & SkipRun & Ru).
rewrite evaluate_eqn in SkipRun;injection SkipRun as <-.
assert(Root1:reached Qz15.entry_call start (Seq Qz9ab.fresh_tx_call (Seq history_ancestor_call after_ancestor)) s)by(eapply reached_child;[exact At|apply seq_right_run;reflexivity]).
destruct(withdrawal_seq_right s caller Qz9ab.fresh_tx_call (Seq history_ancestor_call after_ancestor) eq_refl Ru)as(v & Fresh & Rv).
assert(Root2:reached Qz15.entry_call start (Seq history_ancestor_call after_ancestor)v)by(eapply reached_child;[exact Root1|apply seq_right_run;exact Fresh]).
assert(FreshAt:reached Qz15.entry_call start Qz9ab.fresh_tx_call s)
by(eapply reached_child;[exact Root1|apply seq_left_run]).
pose proof(fresh_call_prior_withdrawal_catalog start s v 0 bo arr pl rows n bs cell M B U P
(N.le_0_l _) FreshAt Fresh Catalog)as PostFresh.
destruct(withdrawal_seq_right v caller history_ancestor_call after_ancestor eq_refl Rv)as(t & Anc & Rt).
assert(Root:reached Qz15.entry_call start after_ancestor t)by(eapply reached_child;[exact Root2|apply seq_right_run;exact Anc]).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(history_ancestor_preserves_catalog v t bo arr pl rows n bs cell (path_mapped _ _ _ _ M Root2) Anc PostFresh)as Ct.
assert(Plt:has_word t(strlit "pl")pl).
{ unfold has_word in *.
pose proof(keeps_local_sound(strlit "pl")(history_ancestor_call,v)eq_refl _ _ Anc(or_introl eq_refl))as K1.
pose proof(keeps_local_sound(strlit "pl")(Qz9ab.fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))as K2.
exact(eq_trans K1(eq_trans K2 Payload)). }

destruct(lreach_first _ _ _ _ Rt)as[(Bad & _)|(q & m & E & Next)];[discriminate Bad|].
change after_ancestor with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq tx_loop tx_loop_tail)))in E.
inversion E;subst.
destruct(lreach_first _ _ _ _ Next)as[(Bad & _)|(q & m & E2 & Next2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of Next2 with lreach _ ?st _ _=>set(entry:=st)in * end.
assert(LoopAt:reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)entry)
by(eapply reached_child;[eapply reached_child;[exact Root|apply lchild_child;exact E]|apply lchild_child;exact E2]).
assert(Loop:reached Qz15.entry_call start tx_loop entry)
by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
assert(PlEntry:has_word entry(strlit "pl")pl)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Plt).
pose proof(prior_withdrawal_catalog_frame t entry bo arr pl rows n bs cell Mt eq_refl Ct)as State.
exact(completed_transactions_supply_catalog start entry caller bo arr pl rows n bs cell M B U P Tx LoopAt Next2 PlEntry State).
Qed.
End Qz1fe4.

Module Qz1fe5.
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
Theorem initialized_beacon_witness_catalog input ctxt s0 k b sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n cell /\w2n cell+8<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs cell.
Proof.
intros D start At Body U P;pose proof(reached_trans _ _ _ _ _ _ At Body)as Sys.
destruct(first_beacon_catalog input ctxt s0 k sys 0 D Sys (N.le_0_l _) U P)
as(b' & first & bo & arr & pl & rows & n & bs & At' & FirstBody & Same & Which & J & W & Index &
hp & directory & parts & keybuf & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(unique_beacon_call_state start b b'(proj1 M)At At')as <-.
destruct(initialized_ordered_replay_block input ctxt s0 k sys 0 D Sys(N.le_0_l _) U P)
as(b0 & top & ws & lo & hi & base0 & r & Site & _ & H & Layout & O).
pose proof(unique_beacon_call_state start b b0(proj1 M)At Site)as <-.
pose proof Layout as(_ & _ & Front & Early & _ & Ws & _ & Base & _).
destruct W as(Pl & B & Lo & PlEnd & Rlo & Rend & Row & Count).
rewrite B in Base;injection Base as <-.
pose proof O as(Before & _).
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(initialized_system_key_address input ctxt s0 k first _ first D First(reached_root _ _))as(owner & Owner & Sk).
rewrite Bfirst in Owner;injection Owner as <-.
assert(KeyEnd:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof J as(h0 & key & log & _ & tab & _ & K & _ & _ & _ & LoLog & JEnd & OEnd & _).
rewrite Sk in K;injection K as <-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(prior_withdrawal_catalog_frame first b bo arr pl rows n bs ws (path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(gas_cell(state_frame first)pl 48=Word rows /\gas_cell(state_frame first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia) Before)(conj Buffer KeyReg)))).
Qed.
End Qz1fe5.

Module Qz1fe6.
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
Import Qz1751 Qz1fe1 Qz1fe2 Qz1fe4 Qz1fe5 Qz1029 Qzd37 Qzcfa Qzcfb Qz257 Qz9c3 Qz208 Qzd71 Qz432.
Import Qz1e2 Qz248 Qz1a0.
Theorem catalog_from_payload_writers input ctxt s0 k b caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->lreach beacon_call_site b withdrawal_stmt caller ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
(forall bo arr pl rows n bs cell t,evaluate(beacon_call,b)=(None,t) ->returned_system_call beacon_call_site b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) ->
(forall bo arr pl rows n bs cell s t,reached Qz15.entry_call start history_call_site s ->evaluate(history_call,s)=(None,t) ->returned_system_call Qz15.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) ->
(forall bo arr pl rows n bs cell s t rv,reached Qz15.entry_call start tx_body s ->
evaluate(tx_body,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) ->
forall cell,FLOOKUP(globals caller)(strlit "ws")=Some(ValWord cell) ->withdrawal_entry_catalog caller cell.
Proof.
intros D start Outer Path U P Beacon History Tx cell Ws.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Outer)as Mb.
destruct(beacon_path_before_withdrawals start b caller M Outer Path)
as(a & h & v & RunBeacon & (first & end1 & rv & First & Frame1 & Run1 & Exit1) & L1 & At & HAt & Mem & Gl & Dom & Byte & Pl0 & RunHistory & (second & end2 & ret & Second & Frame2 & Run2 & Exit2) & L2 & Last & Visit).
destruct(withdrawal_system_prefix beacon_call_site b b caller beacon_args after_beacon (proj1 Mb)(reached_root _ _) Path)
as(a' & LocalRun & Returned & _).
change(evaluate(beacon_call,b)=(None,a'))in LocalRun.
rewrite RunBeacon in LocalRun;injection LocalRun as <-.
pose proof Returned as(f & z & r & LocalFirst & _).
destruct(initialized_beacon_witness_catalog input ctxt s0 k b f D Outer LocalFirst U P)
as(bo & arr & pl & rows & n & bs & ws & Wb & Pl & Front & Before & Cb).
assert(Stable:keeps_key(strlit "ws")outside_state_init beacon_call_site=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Mb) Stable(lreach_reached _ _ _ _ Path))),Wb in Ws;injection Ws as <-.
pose proof(Beacon bo arr pl rows n bs ws a RunBeacon Returned Wb Pl Before Cb)as Ca.
pose proof Ca as(_ & (idx & Journal) & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _).
destruct Journal as(h0 & key & log & owner & tab & Ha & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Ha;rewrite H in Ha,Alloc;injection Alloc as <-.
assert(Ch:prior_withdrawal_catalog h bo arr pl rows n bs ws).
{ apply(prior_withdrawal_catalog_older a h bo arr pl rows n bs ws hp hp (path_mapped _ _ _ _ M At) H
ltac:(unfold heap_ptr_at;now rewrite Gl) (conj(N.le_refl _)(proj2 Range)) Dom Byte).
- intros x _ _;now rewrite Mem.
- intros;now rewrite Gl.
- exact Ca. }
pose proof(History bo arr pl rows n bs ws h v HAt RunHistory (ex_intro _ second(ex_intro _ end2(ex_intro _ ret(conj Second(conj Frame2(conj Run2 Exit2)))))) Wb Pl Before Ch)as Cv.
apply(after_history_catalog_at_call start v caller bo arr pl rows n bs ws M (declaration_base _ _ _ D) U P (fun s t rv X Y=>Tx bo arr pl rows n bs ws s t rv X Y Wb Pl Before) Last Visit).
- unfold has_word in *;now rewrite L2,Pl0,L1.
- exact Cv.
Qed.
End Qz1fe6.

Module Qz1fe7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1087 Qz1089 Qz108a Qzcf0 Qz108b Qz3c6 Qzb67 Qz1a0 Qz96 Qz6a7 Qzba4 Qzce8 Qz1072 Qzb31 Qz45e Qz8a6 Qz1e3 Qz1d0 Qz30f Qz1029 Qz208 Qz87e Qz1e Qz15 Qz432 Qz26 Qz45f Qz1e2 Qzb Qz9b Qzf.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz7d2 Qz5d5 Qz5d6 Qz7b4 Qz248 Qz2bf Qz105a Qzba5 Qzb48 Qz1dd Qz1e3 Qz102a Qz1db Qzd Qz45f.
Import Qz108c Qz108d Qz1059 Qzc4 Qz2c0 Qz3b0 Qz3c6.
Import Qz10df Qz10e0 Qz10e1 Qz10e2 Qz1d1 Qzc93 Qz108f Qz10e3 Qz10e4 Qz10de Qz106c.
Import Qz10e9 Qz10eb Qz10ec Qzc81 Qz7f8.
Import Qz12f2 Qz1f7b Qz10f1 Qza01.
Import Qz1f7c Qz1fac Qz87a Qz1767 Qzd37 Qz7ca Qz819.
Import Qz14a3 Qz1498 Qzd89 Qz1fad Qz2be Qz184e Qz1fab Qz9f8 Qz45e Qz1038 Qz1847 Qz10bb Qz12c Qza27.
Import Qzcfa Qzcfb Qz1fe0 Qz1fe6 Qz1fe5 Qz1751 Qz1fe1 Qzcf9 Qz257 Qz9c3 Qzd71 Qzff3 Qz9af Qz9fa Qz1308 Qz130b Qz150d Qz1e2.
Definition withdrawal_catalog_history {F}(start b:state 64 F):=
(forall bo arr pl rows n bs cell t,evaluate(beacon_call,b)=(None,t) ->returned_system_call beacon_call_site b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t,reached Qz15.entry_call start history_call_site s ->evaluate(history_call,s)=(None,t) ->returned_system_call Qz15.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t rv,reached Qz15.entry_call start tx_body s ->
evaluate(tx_body,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell).
Definition reached_withdrawal_catalogs {F}(start:state 64 F):=forall b u,
reached Qz15.entry_call start beacon_call_site b ->lreach beacon_call_site b withdrawal_stmt u ->
exists cell,FLOOKUP(globals u)(strlit "ws")=Some(ValWord cell) /\withdrawal_entry_catalog u cell.

Theorem histories_supply_withdrawal_catalogs input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
(forall b,reached Qz15.entry_call start beacon_call_site b ->withdrawal_catalog_history start b) ->
reached_withdrawal_catalogs start.
Proof.
intros D start U P History b u Outer Path.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
pose proof(path_code _ _ C _ _ Outer)as Cb.
destruct(withdrawal_system_prefix beacon_call_site b b u beacon_args after_beacon Cb (reached_root _ _) Path)
as(a & LocalRun & (f & z & r & First & _) & _).
destruct(initialized_beacon_witness_catalog input ctxt s0 k b f D Outer First U P)
as(bo & arr & pl & rows & n & bs & ws & Wb & _).
assert(Wu:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ Cb
(eq_refl:keeps_key(strlit "ws")outside_state_init beacon_call_site=true)(lreach_reached _ _ _ _ Path)));exact Wb. }
destruct(History b Outer)as[Beacon [Hist Tx]];exists ws;split;[exact Wu|].
exact(catalog_from_payload_writers input ctxt s0 k b u D Outer Path U P Beacon Hist Tx ws Wu).
Qed.








Theorem shared_withdrawal_replay input ctxt s0 k b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
reached Qz15.entry_call start beacon_call_site b ->reached_withdrawal_catalogs start ->
lexical_frame_calls beacon_call_site b (ordered_live_replay_block start)remaining_after_withdrawals ->
lexical_frame_calls beacon_call_site b (ordered_live_replay_block start)other_ordered_block_call.
Proof.
intros D start U P Outer Cats Other;apply(catalog_closes_withdrawal_writer input ctxt s0 k b D U P Outer);[|exact Other].
intros u ws Path Name _;destruct(Cats b u Outer Path)as(cell & Name' & Cat);rewrite Name in Name';now injection Name' as <-.
Qed.
End Qz1fe7.

Module Qz1fe8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qz785 Qz505 Qza12 Qzf38 Qzf43.
Import Qz120e Qz120d Qz11f0.
Import Qz962 Qz1e5 Qz352 Qz960 Qzef0 Qz191a.
Import Qz4a1 Qz49e Qzf7e Qz120c Qz1ff Qz11e9.
Import Qz1924 Qz13fe Qz1410 Qz1412 Qz13fd Qz1923 Qze04.

Import Qz206 Qz203 Qz1925 Qz13e2 Qz13e1 Qz13e7 Qz2e6 Qz4c5 Qz1e8 Qz4d6.

Lemma operand_fault_observations {F}(origin s:state 64 F) ev rec site f args cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
forall p ls rt r z,swap_catalog_state origin s ev rec /\observed_equal origin s ev rec ->
Qz1d0.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
swap_catalog_state origin z ev rec /\observed_equal origin z ev rec.
Proof.
intros Price M Fr Gap Here p ls rt r z (Live & Watch) Entry Body Good.
split;[exact(operand_catalog_invocation origin site s ev rec f args cost Price M Fr Here p ls rt r z Live Entry Body Good)|].
intros a (Observe & Other);rewrite <-(Watch a(conj Observe Other)).
pose proof(proj1(proj1 Live))as Ev.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(observation_outside ev rec a Gap Observe)as Away.
pose proof Entry as(vs & Args & Look & _);set(en:=set_locals ls(dec_clock s))in *.
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Qz4c5.stack_lookup Look)as ->.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+ destruct(active_frame_read en ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp v Ev Read Body)as(_ & _ & Cells).
exact(Cells a(separated_live_slot ev a 16 Away Roof ltac:(lia))).
+ exact(f_equal (fun d=>fst d a)(pop_exception_memory en z tag ex (proj1 M) Body)).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look en z ex (proj1 M) Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
apply(proj2(to_address_masked_writes en z ev v (proj1 M) Ev ltac:(lia) Body)).
unfold outside_live_frame in Away;lia.
Qed.
End Qz1fe8.

Module Qz1fe9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qz785 Qz505 Qza12 Qzf38 Qzf43.
Import Qz120e Qz120d Qz11f0.
Import Qz962 Qz1e5 Qz352 Qz960 Qzef0 Qz191a.
Import Qz4a1 Qz49e Qzf7e Qz120c Qz1ff Qz11e9.
Import Qz1924 Qz13fe Qz1410 Qz1412 Qz13fd Qz1923 Qze04.

Import Qz1925 Qz2e6 Qz4c5 Qz1e8 Qz4d6.


Import Qz1fe8 Qz1418 Qz13e7 Qz13e2 Qz13e1 Qz13d3 Qz13e3 Qz13df Qz122f Qz769 Qz1c00 Qz206 Qz274 Qz203 Qz1c73 Qz1c85 Qzf58.

Lemma operand_binding_bank {F}(s:state 64 F) ev rec f args cost p ls rt r z:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
Qz1d0.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
bank_excludes_record s ev rec ->bank_excludes_record z ev rec.
Proof.
intros Price M Fr Ev Entry Run Good Bank;pose proof Entry as(vs & Args & Look & _).
set(en:=set_locals ls(dec_clock s))in *;unfold operand_binding_price in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Qz4c5.stack_lookup Look)as ->.
exact(pop_bank en z ev rec r M Ev Fr Run Good Bank).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look en z ex (proj1 M) Run). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes en z ev v (proj1 M) Ev ltac:(lia) Run)as(G & Words).
assert(Keep:forall i,i<=232 ->gas_cell z ev i=gas_cell s ev i)by(intros;unfold gas_cell;apply Words;left;rewrite frame_slot_offset by lia;lia).
destruct Bank as(base & cap & top & B & C & T & Geo);exists base,cap,top;rewrite !Keep,G by lia;auto.
Qed.

Lemma short_operand_dispatch_bank {F}(s t:state 64 F) ev rec (b:word 8):
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
cell_nat s ev 16<opcode_pop_prefix(w2w b) ->eval s frame_opcode_fetch=Some(ValWord(w2w b)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros M Fr Gap (St & Bank & Record) Short Fetch Run;apply(frame_call_banked s t ev rec _ Fetch M Fr Gap);[|exact Run].
intros z r Step Flow;set(en:=dispatch_entry s(w2w b))in *.
set(P:=fun x:state 64 F=>(swap_catalog_state s x ev rec /\observed_equal s x ev rec) /\bank_excludes_record x ev rec).
assert(Data:forall x y,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y Eq ((Live & Watch) & B);split;[split;[exact(swap_catalog_data s x y ev rec Eq Live)|]|exact(bank_exclusion_data x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(short_operand_dispatch ev rec P (fun x H=>proj1(proj1(proj1 H))) Data _ en z (w2w b) r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last (Live & B) Entry Call Good;split.
- exact(operand_fault_observations s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(operand_binding_bank x ev rec f args cost p ls rt o last Price Mx Fx (proj1(proj1(proj1 Live))) Entry Call Good B). }
destruct Body as(((Live & _) & Watch) & B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e & c & E & C & Fe & Low & G & Old).
unfold active_child in E;rewrite(proj1 St)in E;injection E as <-;rewrite(proj1(proj2 St))in C;injection C as <-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->gas_cell z rec i=gas_cell s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold load_table;change(theWord(memory z (rec+n2w 48)%w))with(theWord(gas_cell z rec 48));
change(theWord(memory z (rec+n2w 56)%w))with(theWord(gas_cell z rec 56));rewrite !W by lia;exact Old.
Qed.
End Qz1fe9.

Module Qz1fea.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b7f Qz1c72 Qz1bf2 Qz1c83 Qz1c84 Qz1c85 Qz1c73 Qz1b41 Qz1b3c Qz15 Qz7ca Qz13cc Qz26 Qz45f Qz1e Qzd Qzf.
Open Scope N_scope.

Import Qzd9f Qza1 Qz1fe9 Qz1923 Qz1925 Qzc4 Qz206 Qz203 Qz275 Qz200 Qz274 Qz1418 Qz13e7 Qz13e3 Qz2c4 Qz6f Qzeb Qz136 Qz2e6 Qzaf Qzfa.

Definition short_operand_fetch {F}(s:state 64 F):=exists pc (b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\short_stack_at s b.

Lemma short_step_observations {F}(s t:state 64 F) ev rec j:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->
~cleanup_step s t j ->guest_arenas s ->short_operand_fetch s ->bank_words s t ev rec.
Proof.
intros M Fr Gap L Run Work NC _ (pc & b & Pc & Fetch & child & Active & Short).
unfold active_child in Active;rewrite(proj1(proj1 L))in Active;injection Active as <-.
destruct(frame_iteration_split s t j (proj1 M) Run Work)as[Clean|(p & u & byte & h & P0 & B0 & Call & W & End & _)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(short_operand_dispatch_bank (frame_call_state(before_selection s)pc)u ev rec b M Fr Gap L Short Fetch Call)as Seen.
exact(bank_words_data s u t ev rec (f_equal (@memory_globals _)End)Seen).
Qed.

Definition after_short_cases {F}(s t:state 64 F) j:=after_store_cases s t j /\
(cleanup_step s t j \/ ~short_operand_fetch s).
End Qz1fea.

Module Qz1feb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1ca6 Qz9f5 Qz1b40 Qz1b3d Qz861 Qz12dc Qz1b41 Qz136 Qz1fea Qz15 Qz1e Qzd Qzf Qz1d0 Qz96 Qz45f Qz26 Qzb Qz12c Qz1e3 Qza0 Qz375 Qz791 Qz79a Qz85a Qz85e Qz85d Qz85c Qz858 Qz1ca5 Qz1ca1 Qz7a3 Qz79c Qz7a2 Qz30f Qz7a4 Qz789 Qz1b3c Qz1c84 Qz13cc Qz1c85 Qz7ca Qz2c4 Qz3ba Qz255 Qza1 Qz1dd Qz85b Qz85f Qz860 Qz257 Qz37d Qz1c83 Qz1c73.
Open Scope N_scope.
Definition nonhash_preparation_sites {F}(en:state 64 F) msg addr :=
forall te count,gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word count ->count<>n2w 0 ->
forall entry,reached depth_prepare en deleg_body entry ->forall site s f args b ls rt,
reached deleg_body entry site s ->calls_here site f args ->delegation_unproved f=true ->f<>strlit "keccak256" ->
Qz1d0.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
End Qz1feb.

Module Qz1fec.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import Qzf Qzd Qzb Qz16 Qzfab Qz96 Qz12c Qz136 Qz1e Qz15d Qz15e Qzfc5 Qzef0 Qzda6 Qz769 Qz35c Qzaf Qzf0e Qz2d0 Qz99 Qzb4 Qz1e6 Qz9c Qzd9f.
Open Scope N_scope.

Import Qz1418 Qz13e7 Qz13e2 Qz13e1 Qz13d3 Qz13e3 Qz122f Qz2e6.
Import Qz11ad Qzd5 Qz352.
Import asm.
Import extra.
Import Qz1419 Qzfda Qz1427 Qzfd9 Qz1d0 Qz1dd Qz2ef Qzda6 Qz9d Qz36b Qz12b Qz190.
Import Qz1c0a Qz1c0e Qz1c0d Qz438 Qz1bd7 Qz785 Qzeeb Qzeec Qz1e8 Qz487 Qz483 Qz1bee Qz1bff Qzf0e Qz489 Qz4c5 Qz1e2 Qz258 ProtectedGlobal Qzfe Qze04 Qz30f Qz13fd Qzef0 Qz192f Qz12ca Qz1c0f Qza1.
Import Qz1c1d Qzc41 Qz250 Qz1bf6 Qz754 Qzb0 Qz352 Qz1c1c Qz1c0b Qza0 Qz1930 Qz2c1 Qzc7 Qz47f Qzc Qz2da.
Lemma pop_store_operand {F} root(start origin s t:state 64 F) ev rec key q rv:
let node:=DecCall key quad(strlit "stack_pop")[]q in
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->reached root start node s ->
store_banks origin s ev rec ->evaluate(node,s)=(Some(panSem.Return rv),t) ->
exists x z,reached root start q x /\store_banks origin x ev rec /\spendable x ev=spendable s ev /\
evaluate(q,x)=(Some(panSem.Return rv),z) /\state_frame t=state_frame z.
Proof.
intros node M Fr Gap At Live E.
destruct(binding_returns_with_clock root start s t _ _ _ _ _ rv At E)as(vs & p & ls & rt & val & mid & last & A & Look & _ & Run & Visit & Tail & End & _).
assert(Enter:Qz1d0.entry_call s(strlit "stack_pop")[]p ls rt)by(exists vs;split;[exact A|split;[exact Look|exact(returned_bind_has_clock _ _ _ _ _ _ _ _ E)]]).
assert(Here:calls_here node(strlit "stack_pop")[])by exact(conj eq_refl eq_refl).
pose proof(store_banked_helper root start origin ev rec node (strlit "stack_pop")[] M Fr Gap eq_refl Here s p ls rt _ mid At Live Enter Run I)as B.
pose proof(neutral_stack_invocation root start ev rec (spendable s ev) M Fr node (strlit "stack_pop")[] eq_refl Here s p ls rt _ mid At (conj(proj1(proj1(proj1 Live)))eq_refl) Enter Run I)as(_ & Bal).
exists(set_var key val(set_locals(locals s)mid)),last;split;[exact Visit|split;[exact(store_banks_data origin mid _ ev rec eq_refl B)|split;[exact Bal|exact(conj Tail End)]]].
Qed.
Definition store_neutral f:=member_name(map strlit ["stack_pop";"pc_add"])f.
Import Qz1c21.
Lemma store_suffix_check wide:checked_extra_effects (store_op_mark wide) store_neutral (store_after_charge wide)=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import Qz1c1a.
Lemma store_suffix_debit_in_range {F} wide(origin s x t:state 64 F) ev rec cur gas rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->active_child s ev ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->
bank_store_ready wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached (store_op_body wide) s (store_after_charge wide) x ->store_banks origin x ev rec ->
evaluate((store_after_charge wide),x)=(Some(panSem.Return rv),t) ->spendable t ev=spendable x ev.
Proof.
intros M Fr Gap Ev Len Gas Bound Align Roof At Live E.
set(P:=fun y:state 64 F=>store_banks origin y ev rec /\spendable y ev=spendable x ev).
assert(T:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D _ _ (B & A);split;[exact(store_banks_data origin u v ev rec D B)|].
unfold spendable,Qz352.cell_nat,gas_cell;rewrite(f_equal fst D:memory v=memory u);exact A. }
assert(Helpers:forall site f args,store_neutral f=true ->calls_here site f args ->preserves_invocation (store_op_body wide) s P site f args).
{ intros site f args H Here u p ls rt r z Hit (B & Bal) Enter Run Good.
assert(S:store_helper f=true)by(apply member_name_in in H;destruct H as[<-|[<-|[]]];reflexivity).
assert(N:neutral_stack_call f=true)by(apply member_name_in in H;destruct H as[<-|[<-|[]]];reflexivity).
split;[exact(store_banked_helper (store_op_body wide) s origin ev rec site f args M Fr Gap S Here u p ls rt r z Hit B Enter Run Good)|].
exact(proj2(neutral_stack_invocation (store_op_body wide) s ev rec (spendable x ev) M Fr site f args N Here u p ls rt r z Hit (conj(proj1(proj1(proj1 B)))Bal) Enter Run Good)). }
assert(W:forall q,(store_op_mark wide) q=true ->preserves_phrase (store_op_body wide) s P q).
{ intros q Mark u r v Hit (B & Bal) Step Good.
destruct(store_op_writer_in_range wide origin s ev rec cur gas M Fr Gap Ev Len Gas Bound Align Roof q Mark u r v Hit B Step Good)as(K & G).
exact(conj K(eq_trans G Bal)). }
exact(proj2(checked_extra_effects_sound (store_op_body wide) s P T store_neutral Helpers M (store_op_mark wide) W
(store_after_charge wide) (store_suffix_check wide) x _ t At (conj Live eq_refl) E I)).
Qed.




Import Qz1823.
Local Opaque evaluate guest_table guestAst.
Lemma charge_literal_base {F}(s:state 64 F) (base:word 64) args p ls rt:
mapped s ->Qz1d0.entry_call s(strlit "charge_with_memory")(panLang.Const base::args)p ls rt ->
FLOOKUP ls(strlit "base")=Some(ValWord base).
Proof.
intros M Enter.
apply(forwarded_first_word s(strlit "charge_with_memory")(panLang.Const base)args(strlit "base")base
[(strlit "start",quad);(strlit "size",quad)] One (function_body guestFn_charge_with_memory) One p ls rt
(proj1 M) eq_refl eq_refl ltac:(vm_compute;reflexivity) Enter).
Qed.

Theorem store_op_return_debit_in_range {F} wide(s t:state 64 F) ev rec cur gas rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->store_banks s s ev rec ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->
bank_store_ready wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate((store_op_body wide),s)=(Some(panSem.Return rv),t) ->spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Gap Live Len Gas Fund Align Roof E.
pose proof E as FirstRun;rewrite store_op_shape in FirstRun.
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
destruct(pop_store_operand (store_op_body wide) s s s t ev rec (strlit "start")(store_after_start wide) rv M Fr Gap
ltac:(rewrite <-store_op_shape;apply reached_root) Live FirstRun)as(x & z & At1 & L1 & Bal1 & End1 & Z1).
destruct(pop_store_operand (store_op_body wide) s s x z ev rec (strlit "value")(store_after_value wide) rv M Fr Gap
At1 L1 End1)as(y & u & At2 & L2 & Bal2 & End2 & Z2).
unfold store_after_value in End2,At2.
destruct(returning_sequence (store_payment wide) (store_after_charge wide) y u rv eq_refl End2)as(after & Charge & End).
assert(Visit:reached (store_op_body wide) s (store_after_charge wide) after)by(eapply reached_child;[exact At2|apply seq_right_run;exact Charge]).
unfold store_payment in Charge.
destruct(ordinary_call_exit _ _ _ _ _ Charge I)as(vs & pc & ls & rt & val & mid & A & Look & Exec & _ & ->).
lazymatch type of Charge with evaluate(panLang.Call _ _ ?args,_) =_=>set(argv:=args)in * end.
assert(Enter:Qz1d0.entry_call y(strlit "charge_with_memory")argv pc ls rt)by(exists vs;split;[exact A|split;[exact Look|eapply normal_call_has_clock;exact Charge]]).
pose proof(path_mapped _ _ _ _ M At2)as My.
pose proof(store_charge_call s y mid ev rec argv pc ls rt _ My Fr Gap L2 Enter Exec I)as B3.
pose proof(store_suffix_debit_in_range wide s s _ u ev rec cur gas rv M Fr Gap Ev Len Gas Fund Align Roof Visit
(store_banks_data s mid _ ev rec eq_refl B3) End)as Bal3.
destruct(charge_lookup_inputs y argv pc ls rt My Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
assert(Three:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)))by(eapply charge_literal_base;[exact My|exact Enter]).
rewrite Three in Base;injection Base as <-.
destruct L2 as(B & Buf & Arena).
pose proof(proj1(memory_charge_stack (set_locals ls(dec_clock y)) mid val ev rec (n2w 3)
a b c d h i j k My Fr Buf (proj1(proj1 B)) Arena Three Start Size Exec))as Pay.
change(spendable mid ev+3<=spendable y ev)in Pay.
change(spendable u ev=spendable mid ev)in Bal3.
change(spendable(state_frame t)ev+3<=spendable s ev);rewrite Z1,Z2;change(spendable u ev+3<=spendable s ev);lia.
Qed.
End Qz1fec.

Module Qz1fed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz476 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz7cd Qz7ca Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf Qz207.
Import SourceSemantics.

Import Qz13ff Qz1400.
Import Qz1401 Qz1417 Qz140f Qz4a1 Qz49e Qz1416 Qzf40.
Import Qz1418 Qz1bf0 Qz1414 Qzf45.
Import Qz1bfd Qz1930.
Import Qz1bff Qz1c00 Qz1c03 Qz166 Qz1915 Qz486 Qz35c.
Import Qz1c04 Qz1c16.
Import Qz1c11 Qz1c0f Qzfc5 Qzaf.
Import Qz165 Qz1fec Qz1c1d Qzfda.
Import Qz1c22 Qz1c21.
Import Qz1c1a.
Theorem store_op_event_debit_in_range {F} wide(s t:state 64 F)(b:word 8) price ev rec cur gas:
w2n b=memory_store_byte wide ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->store_banks s s ev rec ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->bank_store_ready wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
event_step s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr Gap Live Len Gas Cap Al Limit (pc & z & rv & Pc & Fetch & Grade & Body & End).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in Body.
assert(Route:exists cost,dispatch_route(w2w b:word 64)dispatcher=Some(cost,Some(nullary_leaf(memory_store_name wide)))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;apply memory_store_route. }
destruct Route as(cost & R);destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
pose proof(memory_store_code wide)as Fn.
destruct(nullary_leaf_returns _ _ en z rv (proj1 M) (nullary_lookup _ _ Fn) Body)as(v & last & E & Mem & G).
pose proof(store_op_return_debit_in_range wide (set_locals FEMPTY (dec_clock en)) last ev rec cur gas v M Fr Gap Live Len Gas Cap Al Limit E)as Debit.
change(spendable(state_frame t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qz352.cell_nat,gas_cell;rewrite Mem;exact Debit.
Qed.

Theorem store_op_event_debit {F} wide(s t:state 64 F)(b:word 8) price ev rec cur gas:
w2n b=memory_store_byte wide ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->store_banks s s ev rec ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
event_step s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof. intros; eapply (store_op_event_debit_in_range wide s t b price ev rec cur gas); eauto; now left. Qed.
End Qz1fed.

Module Qz1fee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz476 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz7cd Qz7ca Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf Qz207.
Import SourceSemantics.

Import Qz13ff Qz1400.
Import Qz981 Qz983 Qz1b7e Qz476 Qz6de Qzf59 Qz207 Qz782 Qz1b7f Qz13cc Qz1239 Qz7cd Qz36a Qz275 Qz6f7 Qz6e7 Qz6df Qz777 Qz774 Qz369 Qz202 Qz35c Qz2dc Qz87e Qz87a Qz6e8.
Import Qz1c74 Qz357 Qz4c6 Qz1b7d Qz363.
Import Qz1c75 Qz1c76 Qz1c01 Qz377 Qz1c77 Qz1c79 Qz1c7a Qz1bf8 Qz1c7b Qz1c7e.
Import Qz1c72 Qz1bf2 Qz1414 Qz1418.
Import Qz1c80 Qz1c73 Qz1c0f Qzfc5.
Import Qz1c85 Qz1429 Qz1fed Qz1c22 Qzfc2.
Theorem in_range_buffer_store_drop wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->checked_live_saved_pairs start ->reached Qz15.entry_call start frame_loop s ->
mapped s ->driver_active s ->clock s<>0 ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
event_step(dec_clock s)t e ->source_work statement_steps frame_iteration(dec_clock s)=Some j ->
~cleanup_step(dec_clock s)t j ->prepared_store_in_range wide (dec_clock s) ->
reflected_potential d s=Some n ->exists depth,gas_drop_check depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem Input.
pose proof(proj1 Mem)as Fetch.
destruct(banked_tick _ _ (initialized_banked_head input ctxt s0 k D Banks Sites s At On Tick))
as(ev & rec & tail & origin & stack & Live & Nest & Spill & _).
pose proof Live as((Es & Rs & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)).
destruct(checked_pair_order start M0 (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M0)Sites))as(U & P).
pose proof(consumer_arenas start s frame_loop 0 M0 (declaration_base _ _ _ D) U P eq_refl At (N.le_0_l _))as Arena.
destruct(store_step_observations_in_range wide (dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next & Watch).
destruct Next as((Et & Rt & _) & _).
destruct(runnable_or_cleanup (dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct Fetch as(addr & Pc0 & B0).
set(byte:=(n2w(memory_store_byte wide):word 8)).
assert(ByteCast:(w2w byte:word 64)=n2w(memory_store_byte wide))by(destruct wide;reflexivity).
rewrite <-ByteCast in B0.
assert(Em:empty_word s)by exact(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D At ltac:(cbn;auto)).
assert(Pay:frame_gas_debit (dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(cleanup_actual_cost (dec_clock s)t j q (proj1 M) Run Work Event).
- pose proof Event as(pc & z & rv & Pc & Fetch & _).
assert(Byte:w2n b=w2n byte)by exact(fetched_byte_agrees (dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
assert(ByteEq:w2n b=memory_store_byte wide)by(destruct wide;exact Byte).
destruct(proj2 Mem ev Es)as(Buf0 & Al & Checked).
destruct(in_range_store_fields wide (dec_clock s) ev rec Fr (proj1 Live) Buf0 Al Checked)as(cur & gas & Len & Gas & Cap & Align & Roof).
pose proof(store_op_event_debit_in_range wide (dec_clock s)t b q ev rec cur gas ByteEq M Fr Gap
(conj(conj Live(fun _ _=>eq_refl))(conj Buf0 Arena)) Len Gas Cap Align Roof Event)as Debit.
unfold frame_gas_debit;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(dispatch_burn_or_keep (dec_clock s)t (opcode_failed b q h) j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+ exfalso;destruct Event as(pc & z & ex & Pc & Fetch & _);destruct Keep as(p & u & P0 & Raise).
rewrite Pc in P0;injection P0 as <-;pose proof(dispatch_revert_byte (frame_call_state(before_selection(dec_clock s))pc) _ b (proj1 M) Raise)as Revert.
pose proof(fetched_byte_agrees (dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;assert(w2n byte<>253)by(destruct wide;discriminate);lia.
+ unfold frame_gas_debit;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(frame_gas_debit_sound (dec_clock s)t ev rec e (Ready ev rec Es Rs) Rt Event Pay)as Drop.
exact(nested_local_drop (dec_clock s)t ev rec tail origin stack d n Nest (conj Es(conj Rs Spill)) Et Rt Watch Drop Input).
Qed.

Theorem checked_buffer_store_drop wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->checked_live_saved_pairs start ->reached Qz15.entry_call start frame_loop s ->
mapped s ->driver_active s ->clock s<>0 ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
event_step(dec_clock s)t e ->source_work statement_steps frame_iteration(dec_clock s)=Some j ->
~cleanup_step(dec_clock s)t j ->prepared_store_for wide (dec_clock s) ->
reflected_potential d s=Some n ->exists depth,gas_drop_check depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem.
exact(in_range_buffer_store_drop wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC
(prepared_store_check_sound wide (dec_clock s) Mem)).
Qed.

Theorem funded_store_drop wide input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->checked_live_saved_pairs start ->reached Qz15.entry_call start frame_loop s ->
mapped s ->driver_active s ->clock s<>0 ->evaluate(frame_iteration,dec_clock s)=(None,t) ->
event_step(dec_clock s)t e ->source_work statement_steps frame_iteration(dec_clock s)=Some j ->
~cleanup_step(dec_clock s)t j ->store_fetch_for wide (dec_clock s) ->
(forall ev,active_child s ev ->placed_frame_buffer s ev /\len_aligned s ev) ->
reflected_potential d s=Some n ->n<=200000001 ->exists depth,gas_drop_check depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Fetch Placed Input Limit.
apply(checked_buffer_store_drop wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC);[|exact Input].
split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as[Buf Align].
exact(conj Buf (store_range_from_potential s ev d n Active Align Input Limit)).
Qed.
End Qz1fee.

Module Qz1fef.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qz200 Qza0 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz357 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz1e Qz2dc.
Import Qz364.
Import Qz365 Qz367.
Import Qz368 Qz369 Qz2d0 Qz366.
Import Qz142a Qz36a.
Definition funded_geometry {F} root (start:state 64 F) (credit:N):=
(forall s t b k,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->
event_step(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/ b=n2w 91) ->basic_geometry s) /\
(forall s t b,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->raises_directly b=true ->
failed_frame_call (dec_clock s)t b ->exception_geometry(state_frame s)) /\
(forall s t e n,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->event_step(dec_clock s)t e ->
unpriced_spill_case e ->gas_potential s n ->n<=credit ->exists m,gas_potential t m /\m<n).
Lemma funded_geometry_steps {F} root (start:state 64 F) credit:funded_geometry root start credit ->bounded_spill_transitions root start credit.
Proof.
intros (Basic & Rejected & Other) s t n Site M On Fuel Pot Bound Run Active.
destruct(Qzeb.source_work_total statement_steps frame_iteration (dec_clock s)) as (j & W).
destruct(runnable_or_cleanup (dec_clock s)t j Run W) as [Clean|Live].
{ exact(Other s t (frame_cleanup j) n Site M On Fuel Run Active Clean Logic.I Pot Bound). }
destruct(detailed_frame_row (dec_clock s)t j (proj1 M) Run W) as [Cleanup|[(b & k & Returned)|(b & k & h & Failed & Path)]].
- exact(Other s t (frame_cleanup j) n Site M On Fuel Run Active Cleanup Logic.I Pot Bound).
- destruct(classical_dec(b=n2w 0 \/ b=n2w 91)) as [Known|Rest].
+ exact(basic_event_debit s t b k n (proj1 M) Known (basic_geometry_active s Live (Basic s t b k Site M On Fuel Run Active Returned Known)) Pot Returned).
+ apply(Other s t (opcode_returned b k) n Site M On Fuel Run Active Returned);[split;[exact(returned_byte_valid (dec_clock s)t b k Returned)|tauto]|exact Pot|exact Bound].
- destruct(raises_directly b) eqn:B.
+ apply(invalid_opcode_pays (dec_clock s)t b n (proj1 M) (exception_geometry_active (state_frame s) Live (Rejected s t b Site M On Fuel Run Active B Path))).
* exact(potential_memory s (dec_clock s) n eq_refl eq_refl Pot).
* exact B.
* exact Path.
+ exact(Other s t (opcode_failed b k h)n Site M On Fuel Run Active Failed B Pot Bound).
Qed.
End Qz1fef.

Module Qz1ff0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz476 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz7cd Qz7ca Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf Qz207.
Import SourceSemantics.

Import Qz13ff Qz1400.
Import Qz981 Qz983 Qz1b7e Qz476 Qz6de Qzf59 Qz207 Qz782 Qz1b7f Qz13cc Qz1239 Qz7cd Qz36a Qz275 Qz6f7 Qz6e7 Qz6df Qz777 Qz774 Qz369 Qz202 Qz35c Qz2dc Qz87e Qz87a Qz6e8.
Import Qz1c74 Qz357 Qz4c6 Qz1b7d Qz363.
Import Qz1c75 Qz1c76 Qz1c01 Qz377 Qz1c77 Qz1c79 Qz1c7a Qz1bf8 Qz1c7b Qz1c7e.
Import Qz1c72 Qz1bf2 Qz1414 Qz1418.
Import Qz1c80 Qz1c73 Qz1c0f Qzfc5.
Import Qz1c85 Qz1429 Qz1fed Qz1c22 Qzfc2.
Import Qz1fee Qz1fef Qz783 Qz780 Qz0.
Import Submission.
Import Challenge NatE SubmissionModel.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qz200 Qza0 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz357 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz1e Qz2dc.
Import Qz364.
Import Qz365 Qz367.
Import Qz368 Qz369 Qz2d0 Qz366.
Import Qz142a Qz36a.
Definition aligned_store_event {F}(s t:state 64 F):=exists wide j,
source_work statement_steps frame_iteration(dec_clock s)=Some j /\~cleanup_step(dec_clock s)t j /\
store_fetch_for wide (dec_clock s) /\forall ev,active_child s ev ->placed_frame_buffer s ev /\len_aligned s ev.
Definition funded_other_events {F} root (start:state 64 F) (credit:N):=
(forall s t b k,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->
event_step(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/ b=n2w 91) ->basic_geometry s) /\
(forall s t b,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->raises_directly b=true ->
failed_frame_call (dec_clock s)t b ->exception_geometry(state_frame s)) /\
(forall s t e n,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->event_step(dec_clock s)t e ->
unpriced_spill_case e ->gas_potential s n ->n<=credit ->~aligned_store_event s t ->exists m,gas_potential t m /\m<n).
End Qz1ff0.

Module Qz1ff1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c1a Qza Qzf Qzd Qz15e Qzfce Qz160 Qz133 Qzfda Qz1c21 Qz1e Qz6f Qz206 Qz200 Qz203 Qz275 Qz1fed Qz1c22 Qzfa Qz1c04 Qz1c17 Qza0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.










Import Qz166 Qz165 Qz1915 Qzd9f Qz96 Qz1c85 Qz1ff0 Qz769 Qzda6 Qz352 Qz364 Qz1c76 Qz1428.




Definition store_extends_current_memory {F} (s:state 64 F)(b:word 8):=
exists ev wide a c d h,active_child s ev /\w2n b=memory_store_byte wide /\
fst(evaluate(function_body guestFn_stack_pop,state_frame s))=Some(panSem.Return(call_value a c d h)) /\
w2n(load_table(memory s)ev 32)<w2n(saturated_operand a c d h)+(if wide then 32 else 1) /\ wide=true /\ dimword 64+w2n(load_table(memory s)ev 40)<w2n(saturated_operand a c d h)+32.



Import Qz1d0 Qz2dc Qz368 Qz275 Qz2c4 Qz1e3 Qz207 Qz206.
End Qz1ff1.

Module Qz1ff2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz476 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz7cd Qz7ca Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf Qz207.
Import SourceSemantics.

Import Qz13ff Qz1400.
Import Qz981 Qz983 Qz1b7e Qz476 Qz6de Qzf59 Qz207 Qz782 Qz1b7f Qz13cc Qz1239 Qz7cd Qz36a Qz275 Qz6f7 Qz6e7 Qz6df Qz777 Qz774 Qz369 Qz202 Qz35c Qz2dc Qz87e Qz87a Qz6e8.
Import Qz1c74 Qz357 Qz4c6 Qz1b7d Qz363.
Import Qz1c75 Qz1c76 Qz1c01 Qz377 Qz1c77 Qz1c79 Qz1c7a Qz1bf8 Qz1c7b Qz1c7e.
Import Qz1c72 Qz1bf2 Qz1414 Qz1418.
Import Qz1c80 Qz1c73 Qz1c0f Qzfc5.
Import Qz1c85 Qz1429 Qz1fed Qz1c22 Qzfc2.
Import Qz1fee Qz1fef Qz783 Qz780 Qz0.
Import Submission.
Import Challenge NatE SubmissionModel.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qzf Qzd Qzb Qz203 Qz200 Qza0 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz357 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz1e Qz2dc.
Import Qz364.
Import Qz365 Qz367.
Import Qz368 Qz369 Qz2d0 Qz366.
Import Qz142a Qz36a.
Import Qz769 Qz1ff0 Qz1429 Qz1c85 Qz12c.
Definition saturated_store_debits {F} root(start:state 64 F) credit:=forall s t e n,
reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->event_step(dec_clock s)t e ->
unpriced_spill_case e ->gas_potential s n ->200000001<n<=credit ->aligned_store_event s t ->
(exists ev,active_child s ev /\w2n(load_table(memory s)ev 64)=18446744073709551615) ->
exists m,gas_potential t m /\m<n.
Theorem word_store_geometry input ctxt s0 k credit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->checked_live_saved_pairs start ->funded_other_events Qz15.entry_call start credit ->
saturated_store_debits Qz15.entry_call start credit ->funded_geometry Qz15.entry_call start credit.
Proof.
intros D start Banks Sites (Basic & Rejected & Other) Saturated;split;[exact Basic|split;[exact Rejected|]].
intros s t e n At M On Tick Run End Event Case Pot Bound.
destruct(classic(aligned_store_event s t))as[Aligned|Miss];[|exact(Other s t e n At M On Tick Run End Event Case Pot Bound Miss)].
destruct(proj1(reflected_potential_exact s n)Pot)as(d & Read).
pose proof Aligned as(wide & j & Work & NC & Fetch & Placed).
destruct(classic(exists ev,active_child s ev /\w2n(load_table(memory s)ev 64)=18446744073709551615))as[Full|Room].
- destruct(N.le_gt_cases n 200000001)as[Low|High].
+ destruct(funded_store_drop wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Fetch Placed Read Low)as(depth & Check).
unfold gas_drop_check in Check;destruct(reflected_potential depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply reflected_potential_exact;exists depth;exact Next|now apply N.ltb_lt].
+ exact(Saturated s t e n At M On Tick Run End Event Case Pot (conj High Bound) Aligned Full).
- assert(Ready:prepared_store_for wide (dec_clock s)).
{ split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as(Buf & len & Len & Align);split;[exact Buf|].
unfold store_range_check;apply andb_true_iff;split.
- apply N.eqb_eq;unfold load_table,gas_cell in *;change(w2n(theWord(memory s(ev+n2w 32)%w)) mod 32=0);now rewrite Len.
- apply N.ltb_lt;change(w2n(load_table(memory s)ev 64)<18446744073709551615).
assert(NotFull:w2n(load_table(memory s)ev 64)<>18446744073709551615)by(intro Eq;apply Room;now exists ev).
pose proof(w2n_lt(load_table(memory s)ev 64));change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(checked_buffer_store_drop wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Ready Read)as(depth & Check).
unfold gas_drop_check in Check;destruct(reflected_potential depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply reflected_potential_exact;exists depth;exact Next|now apply N.ltb_lt].
Qed.
End Qz1ff2.

Module Qz1ff3.
Import Qz6df.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz7ca Qz7cd Qz95f Qz777 Qz6e7 Qz275 Qz6f7 Qz774 Qz352 Qz35b Qz2dc Qz207 Qz206 Qz36a Qz36b Qzaf Qz13e5 Qz377 Qz6e8 Qz1e Qz26 Qz45f Qz1d0 Qz1dd Qz1e3 Qzf Qzd Qzb Qz6de Qza0 Qz2df Qzf58 Qz70 Qz2d0 Qzef0 Qz2c4 Qz2ef Qz775 Qz367 Qz37a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz87e Qz87a Qz6ef.
Import Qz13e3 Qz13d3 Qz13e4 Qz122f Qz13b8 Qzd9f Qzf0e Qz12c Qz980.
Import Qz378 Qz1c74 Qz1b7f Qz13e6 Qz1ff0.
Definition remaining_funded_events {F} root(start:state 64 F) credit:=
forall s t e n,reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->event_step(dec_clock s)t e ->
needs_transition_proof e ->push_event e=false ->immediate_event e=false ->
gas_potential s n ->n<=credit ->~aligned_store_event s t ->exists m,gas_potential t m /\m<n.

Theorem banked_funded_events input ctxt s0 k credit:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->checked_live_saved_pairs start ->remaining_funded_events Qz15.entry_call start credit ->
funded_other_events Qz15.entry_call start credit.
Proof.
intros D start Banks Sites Other.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(checked_pair_order start M0 (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M0)Sites))as(U & P).
assert(Fields:forall s,reached Qz15.entry_call start frame_loop s ->driver_active s ->clock s<>0 ->
frame_chain_layout s /\active_operands s /\guest_arenas s /\empty_word s).
{ intros s Hit On Tick.
destruct(initialized_banked_head input ctxt s0 k D Banks Sites s Hit On Tick)
as(ev & rec & tail & root & stack & Live & Nest & Spill & _).
assert(Head:executing_allocated_head s)by(exists ev,rec,tail,root,stack;auto).
pose proof(consumer_arenas start s frame_loop 0 M0 (declaration_base _ _ _ D) U P eq_refl Hit (N.le_0_l _))as Arena.
split;[|split;[|split;[exact Arena|exact(installed_frame_words input ctxt s0 k Qz15.entry_call frame_loop s (strlit "evm_empty") D Hit (or_introl eq_refl))]]].
- intros child r older Ch;destruct(current_inputs s child r older Ch)as(d & I);apply located_frame_exact.
exact(proj1(executing_allocated_checks s d child r older Head I)).
- intros child r older Ch;destruct(current_inputs s child r older Ch)as(d & I).
destruct Arena as(hp & fp & sp & Ptr & Ord);apply(stack_check_sound s child r older hp fp sp Ptr Ord).
exact(proj2(proj2(executing_allocated_checks s d child r older Head I)hp fp sp Ptr)). }
split;[|split].
- intros s t b j Hit M On Tick _ _ _ _ ev rec tail Ch.
exact(placed_basic ev rec tail (proj1(Fields s Hit On Tick)ev rec tail Ch)).
- intros s t b Hit M On Tick _ _ _ _.
destruct(Fields s Hit On Tick)as(Geo & _ & _ & Empty).
apply(placed_exception (state_frame s) M Empty).
intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(same_memory_chain (state_frame s) s _ _ _ eq_refl Ch)).
- intros s t e n Hit M On Tick Run Active _ _ Pot Bound NoStore.
destruct(Fields s Hit On Tick)as(Geo & Ops & Arena & Empty).
refine(local_frame_debit s t n M Empty Geo (fun _ _ _=>Ops) (fun _ _ _=>conj Ops Arena) _ Run Pot).
intros event Step Need Push Imm Input;exact(Other s t event n Hit M On Tick Run Active Step Need Push Imm Input Bound NoStore).
Qed.
End Qz1ff3.

Module Qz1ff4.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz864 Qz863 Qz3c6.
Import Qz98c.
Import Qz865 Qz991 Qz993 Qz990.
Import Qz998 Qz994 Qz98e.
Local Opaque guestAst guest_table evaluate.
Definition decoder_writer (p:prog 64) f:=
decoder_rlp f || bool_decide(f=strlit "mpt_fail") ||bool_decide(p=clear_balance).
Example decoder_writer_sites:site_writer_check decoder_store_class (fun _ _=>false) decoder_writer decoder_body=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Theorem decoder_high_writes input ctxt s0 k site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start site s ->calls_here site(strlit "decode_account_from_leaf")args ->
Qz1d0.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->
(forall q u g xs body loc sh,reached b(set_locals ls(dec_clock s))q u ->calls_here q g xs ->
List.In g decoder_rlp_names ->Qz1d0.entry_call u g xs body loc sh ->table_writes_separate body(set_locals loc(dec_clock u))addr) ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter Floor Rlp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
apply(site_writer_footprint decoder_store_class (fun _ _=>false) decoder_writer decoder_body en addr decoder_writer_sites).
- intros q u g xs body loc sh Visit Call Class Entry;unfold decoder_writer in Class;repeat rewrite Bool.orb_true_iff in Class.
destruct Class as[[Read|Fail]|Clear].
+ unfold decoder_rlp in Read;apply existsb_exists in Read as(name & In & Eq);apply bool_decide_spec in Eq;subst;exact(Rlp _ _ _ _ _ _ _ Visit Call In Entry).
+ apply bool_decide_spec in Fail;subst g.
assert(Fn:FLOOKUP guest_table(strlit "mpt_fail")=Some([(strlit "code",One)],(function_body guestFn_mpt_fail,One)))by(vm_compute;reflexivity).
pose proof Entry as(_vs & _ & Lu & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ en C _ _ Visit) Fn Lu)as ->.
apply(site_writer_footprint (fun _ _=>false)(fun _ _=>false)(fun _ _=>false) (function_body guestFn_mpt_fail) (set_locals loc(dec_clock u)) addr eq_refl);intros;discriminate.
+ apply bool_decide_spec in Clear;subst q;destruct Call as[Name Args];change(strlit "memzero"=g)in Name;subst g;subst xs.
exact(decoder_clear_writes start s u site args _ ls rt body loc sh addr M Base At Here Enter Visit Entry Floor).
- intros a e u dst v Visit Class Dest Val;unfold decoder_store_class in Class;apply Bool.orb_true_iff in Class as[Fixed|Lane].
+ apply existsb_exists in Fixed as(i & Inside & Eq);apply bool_decide_spec in Eq;subst a.
destruct(initialized_decoder_field_width start s u site args _ ls rt i e v (proj1 M)
(installed_root_constants input ctxt s0 k D) At Here Enter Visit Val)as(w & ->).
exact(decoder_scalar_field_misses _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i Inside) Floor Dest).
+ apply Bool.andb_true_iff in Lane as[Eq Scalar];apply bool_decide_spec in Eq;subst a.
destruct(scalar_rhs_value e u v Scalar Val)as(w & ->);split;[|exact Logic.I].
pose proof(initialized_lane_room start s site args _ ls rt M Base At Here Enter e u dst Visit Dest);intro Eq;subst;lia.
- intros;discriminate.
Qed.
End Qz1ff4.

Module Qz1ff5.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz864 Qz863 Qz3c6.
Import Qz98c.
Import Qz865 Qz991 Qz993 Qz990.
Import Qz998 Qz994 Qz98e.
Import Qz12dc Qz1ff4 Qz125c Qz795 Qz2da.
Local Opaque guestAst guest_table evaluate.
Definition rlp_record_store_sites:=Eval vm_compute in
List.filter any_store (subs(function_body guestFn__rlp_validate_items_body)++subs(function_body guestFn_rlp_list_to_slices)).


Definition unlisted_rlp_store (q:prog 64):=match q with
|Store _ _=>negb(existsb(fun p=>bool_decide(p=q))rlp_record_store_sites)
|StoreByte _ _=>true|_=>false end.
Definition decoder_rlp_callees:=Eval vm_compute in grow_preparation 12 decoder_rlp_names.
Definition in_decoder_rlp:=member_name decoder_rlp_callees.
Example rlp_writers_closed:forallb(excluded_entry unlisted_rlp_store in_decoder_rlp)(functions guestAst)=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Lemma rlp_member g:List.In g decoder_rlp_names ->in_decoder_rlp g=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition rlp_writes_miss {F}(en:state 64 F) addr:=forall a e u dst v,
List.In (Store a e) rlp_record_store_sites ->reached decoder_body en (Store a e) u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v).
Theorem decoder_from_rlp_stores input ctxt s0 k site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start site s ->calls_here site(strlit "decode_account_from_leaf")args ->
Qz1d0.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->
rlp_writes_miss (set_locals ls(dec_clock s))addr ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Safe.
apply(decoder_high_writes input ctxt s0 k site s args b ls rt addr D At Here Enter High).
intros q u g xs body loc sh Visit Call In Entry.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ start Cs _ _ At)as C.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code L)as ->.
set(en:=set_locals ls(dec_clock s))in *;pose proof(path_code _ en C _ _ Visit)as Cu.
pose proof(excluded_body _ _ rlp_writers_closed u g xs body loc sh Cu Entry (rlp_member g In))as Checked.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Call Entry)as AtBody.
split.
- intros a e st dst v Hit Dest Val.
pose proof(excluded_reach _ _ rlp_writers_closed _ (set_locals loc(dec_clock u)) _ _ Cu Checked Hit)as Listed.
cbn[unlisted_rlp_store]in Listed;apply Bool.negb_false_iff in Listed;apply existsb_exists in Listed as(p & Ip & Eq).
apply bool_decide_spec in Eq;subst p;exact(Safe a e st dst v Ip (reached_trans _ _ _ _ _ _ AtBody Hit) Dest Val).
- intros a e st dst Hit;pose proof(excluded_reach _ _ rlp_writers_closed _ (set_locals loc(dec_clock u)) _ _ Cu Checked Hit);discriminate.
Qed.
End Qz1ff5.

Module Qz1ff6.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz864 Qz863 Qz3c6.
Import Qz98c.
Import Qz865 Qz991 Qz993 Qz990.
Import Qz998 Qz994 Qz98e.
Import Qz12dc Qz1ff4 Qz125c Qz795 Qz2da.
Local Opaque guestAst guest_table evaluate.

Import Qz1ff5 Qz9b0 Qz1c96 Qz1010 Qz100f Qz9e Qz9d.
Definition push_locals:list(varname*shape):=[(strlit "after",One);(strlit "end",One);(strlit "top",One)].
Lemma parser_push_writes {F}(en:state 64 F) addr:
code en=guest_table ->tab_shaped push_locals en ->msg_scratch_avoids en addr ->
table_writes_separate allocate_and_save en addr.
Proof.
intros C Loc Room;unfold allocate_and_save.
apply(fresh_decall en _ _ _ _ push_locals [] 24 addr C);try reflexivity.
- exact Loc.
- intros h I;contradiction.
- exact(scratch_room en (n2w 24) addr C Room).
Qed.
Definition push_stores:=Eval vm_compute in List.filter any_store(subs save_frame).
Definition push_write(q:prog 64):=match q with Store a (Var Local k)=>
match fixed_offset(strlit "rec")a with Some _=>member_name(map strlit ["after";"end";"top"]) k|_=>false end|_=>false end.
Definition at_push(q:prog 64):=match q with DecCall k One f [Const n] _ =>
bool_decide(k=strlit "rec") && bool_decide(f=strlit "scratch_alloc") && (w2n n=?24)|_=>false end.
Definition decoder_push_names:=Eval vm_compute in grow_preparation 12 [strlit "decode_account_from_leaf"].
Definition decoder_push_call:=member_name decoder_push_names.
Example parser_push_cut:
forallb(cut_entry at_push push_write decoder_push_call)(functions guestAst)=true /\
before_cut at_push push_write decoder_push_call decoder_body=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;auto.
Qed.
Import Qz342.
Example push_bindings:guest_sites at_push decoder_body=[allocate_and_save].
Proof. vm_compute;reflexivity. Qed.
Example marked_push_stores:forallb push_write push_stores=true.
Proof. vm_compute;reflexivity. Qed.
Definition slice_stores:=Eval vm_compute in List.filter any_store(subs(function_body guestFn_rlp_list_to_slices)).
Example parser_store_partition:rlp_record_store_sites=push_stores++slice_stores.
Proof. reflexivity. Qed.
Theorem decoder_parser_stores {F}(en:state 64 F) addr:
code en=guest_table ->
(forall x,reached decoder_body en allocate_and_save x ->tab_shaped push_locals x /\msg_scratch_avoids x addr) ->
(forall a e u dst v,List.In(Store a e)slice_stores ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)) ->
rlp_writes_miss en addr.
Proof.
intros C Push Slices a e u dst v Listed Visit Dest Value;rewrite parser_store_partition in Listed.
apply in_app_or in Listed as[Ip|Ip];[|exact(Slices _ _ _ _ _ Ip Visit Dest Value)].
assert(Bad:before_cut at_push push_write decoder_push_call(Store a e)=false).
{ cbn[before_cut at_push];assert(W:push_write(Store a e)=true)by(exact((proj1(forallb_forall _ _))marked_push_stores _ Ip)).
now rewrite W. }
destruct(reached_cut _ _ _ (proj1 parser_push_cut) _ _ _ _ C (proj2 parser_push_cut) Bad Visit)as(q & x & K & At & R).
pose proof(reached_selected at_push _ _ _ _ C At K)as Pick;rewrite push_bindings in Pick;destruct Pick as[<-|[]];destruct(Push x At)as(Sh & Room).
exact(proj1(parser_push_writes x addr(path_code _ _ C _ _ At) Sh Room) a e u dst v R Dest Value).
Qed.
End Qz1ff6.

Module Qz1ff7.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz864 Qz863 Qz3c6.
Import Qz98c.
Import Qz865 Qz991 Qz993 Qz990.
Import Qz998 Qz994 Qz98e.
Import Qz12dc Qz1ff4 Qz125c Qz795 Qz2da.
Local Opaque guestAst guest_table evaluate.

Import Qz1ff5 Qz9b0 Qz1c96 Qz1010 Qz100f Qz9e Qz9d.

Import alist.
Import Qz1ff6 Qz958 Qz3eb Qz8e Qz1029 Qz174f Qz342.
Definition push_shape x sh:=match tab_find push_locals x with Some expected=>bool_decide(sh=expected)|None=>true end.
Lemma push_shape_update {F}(s:state 64 F) x sh v:tab_shaped push_locals s ->
push_shape x sh=true ->shape_of v=sh ->tab_shaped push_locals(set_var x v s).
Proof.
intros P Ty <- y sy w Y Found;cbn[set_var set_locals locals]in Found;rewrite FLOOKUP_UPDATE in Found.
destruct(decide _)as[->|_];[injection Found as <-;unfold push_shape in Ty;rewrite Y in Ty;now apply bool_decide_spec in Ty|exact(P _ _ _ Y Found)].
Qed.
Lemma push_shape_run {F} p(s t:state 64 F) r:
shape_checked p=true ->tab_shaped push_locals s ->evaluate(p,s)=(r,t) ->resumes r ->tab_shaped push_locals t.
Proof.
intros Check P Run Ok x sh v X V.
pose proof(shape_checked_sound x p Check s t r Run Ok)as Same;unfold slot_shape in Same;rewrite V in Same.
destruct(FLOOKUP(locals s)x)as[w|]eqn:Old;[injection Same as ->;exact(P _ _ _ X Old)|discriminate].
Qed.
Lemma parser_lexical_shapes {F} p(s u:state 64 F) q:
shape_checked p=true ->decls_good push_shape p=true ->tab_shaped push_locals s ->
lreach p s q u ->tab_shaped push_locals u.
Proof.
intros S D P R;assert(I:shape_checked q=true /\decls_good push_shape q=true /\tab_shaped push_locals u).
{ induction R as[|a st b fin Visit IH Edge];[auto|destruct IH as(C & G & Ts)].
destruct Edge;cbn[shape_checked decls_good]in C,G;try discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply push_shape_update;eauto]].
- apply andb_true_iff in G;apply andb_true_iff in C;tauto.
- apply andb_true_iff in G as[_ G];apply andb_true_iff in C as[K C];split;[exact C|split;[exact G|exact(push_shape_run _ _ _ _ K Ts H Logic.I)]].
- apply andb_true_iff in G;apply andb_true_iff in C;destruct(negb _);tauto.
- auto.
- split;[exact C|split;[exact G|apply(push_shape_run _ (dec_clock s0) _ _ C Ts H2);destruct H3 as[->| ->];exact Logic.I]].
- destruct dst as[[sc nm]|];try destruct sc;discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply(push_shape_update (set_locals(locals s0)u));eauto]].
} tauto.
Qed.
Definition push_owner(d:funname*(list(varname*shape)*(prog 64*shape))):=
match collect_sites at_push(fst(snd(snd d)))with []=>true|_=>function_good push_shape d &&shape_checked(fst(snd(snd d)))end.
Example push_owners:forallb push_owner(functions guestAst)=true.
Proof. vm_compute;destruct(excluded_middle_informative (One=One));congruence. Qed.
Theorem decoder_push_shapes {F}(en x:state 64 F):
code en=guest_table ->reached decoder_body en allocate_and_save x ->tab_shaped push_locals x.
Proof.
intros C Hit;destruct(activation_split _ _ _ _ Hit)as[Inside|(site & s & f & args & b & ls & rt & At & Here & Entry & Inside)].
- pose proof(ProofBatch0073.Qz174f.selected_lexical_site _ _ _ _ at_push Inside eq_refl)as Bad;change(List.In allocate_and_save [])in Bad;contradiction.
- pose proof(ProofBatch0073.Qz174f.selected_lexical_site _ _ _ _ at_push Inside eq_refl)as Mark.
pose proof(path_code _ _ C _ _ At)as Cs.
destruct Entry as(vs & Args & Look & Clock);unfold lookup_code in Look;rewrite Cs in Look.
destruct(FLOOKUP guest_table f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_ && _)%bool eqn:OK in Look;[injection Look as <- <- <-|discriminate Look].
pose proof((proj1(forallb_forall _ _))push_owners _(guest_table_in f _ Fn))as Owner.
unfold push_owner in Owner;cbn[fst snd]in Owner;destruct(collect_sites at_push body);[contradiction|].
apply andb_true_iff in Owner as[G Shape];apply andb_true_iff in G as[Body Params].
refine(parser_lexical_shapes body _ x allocate_and_save Shape Body _ Inside).
intros key sy v T L;cbn[set_locals locals]in L.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in L;destruct(ALOOKUP _ _)as[w|]eqn:A;[injection L as ->|discriminate].
apply ALOOKUP_In in A;apply List.in_rev in A;apply andb_true_iff in OK as[_ OK];apply bool_decide_spec in OK.
pose proof((proj1(forallb_forall _ _))Params _(zip_shapes ps vs key v OK A))as K.
change(push_shape key(shape_of v)=true)in K;unfold push_shape in K;rewrite T in K;now apply bool_decide_spec in K.
Qed.

Definition decoder_parser_sites {F}(en:state 64 F) addr:=
(forall x,reached decoder_body en allocate_and_save x ->msg_scratch_avoids x addr) /\
(forall a e u dst v,List.In(Store a e)slice_stores ->reached decoder_body en(Store a e)u ->
eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)).
Theorem decoder_parser_sites_sound {F}(en:state 64 F) addr:
code en=guest_table ->decoder_parser_sites en addr ->rlp_writes_miss en addr.
Proof.
intros C [Room Slices];apply(decoder_parser_stores en addr C);[|exact Slices].
intros x At;split;[exact(decoder_push_shapes en x C At)|exact(Room x At)].
Qed.
End Qz1ff7.

Module Qz1ff8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1c Qz9b Qz16fa Qz1029 Qz174f Qz342 Qz1e Qzf Qz1d0 Qz1dd Qz30f Qz1e3 Qz26 Qz1010 Qz2da Qz255 Qz2ef Qz958 Qz16c3 Qz16f2 Qz1192 Qz309 Qz1ee Qz15.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Definition slice_descriptor_store (q:prog 64):=match q with
|Store(Op Add(Var Local arr::_))e=>bool_decide(arr=strlit "arr") &&
match e with
|Var Local t=>bool_decide(t=strlit "total")
|Op Add[Var Local p;Var Local off]=>bool_decide(p=strlit "p") &&bool_decide(off=strlit "off")
|_=>false end
|_=>false end.
Definition descriptor_owner(d:funname*(list(varname*shape)*(prog 64*shape))):=
match collect_sites slice_descriptor_store(fst(snd(snd d)))with
|[]=>true|_=>bool_decide(fst d=strlit "rlp_list_to_slices")end.
Example descriptor_owners:forallb descriptor_owner(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem descriptor_store_misses_gap input ctxt initial k root en u de dv dst v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call(set_clock k initial)root en ->
mapped en ->collect_sites slice_descriptor_store root=[] ->
slice_descriptor_store(Store de dv)=true ->reached root en(Store de dv)u ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->scratchStart<=w2n addr ->
misses_words addr dst(flatten v).
Proof.
intros Decls Origin M NoneAtRoot Mark Hit D V Gap.
destruct(activation_split _ _ _ _ Hit)as[Inside|(site & s & f & args & b & ls & rt & At & Here & Entry & Inside)].
- pose proof(ProofBatch0073.Qz174f.selected_lexical_site _ _ _ _ _ Inside Mark)as E;rewrite NoneAtRoot in E;contradiction.
- pose proof(ProofBatch0073.Qz174f.selected_lexical_site _ _ _ _ _ Inside Mark)as InBody.
pose proof(path_code _ _ (proj1 M) _ _ At)as C;pose proof Entry as(vs & _ & Look & _).
unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof((proj1(forallb_forall _ _))descriptor_owners _(guest_table_in f _ Fn))as Owner.
unfold descriptor_owner in Owner;cbn[fst snd]in Owner;destruct(collect_sites slice_descriptor_store body);[contradiction|].
apply bool_decide_spec in Owner;subst f;destruct sl_lookup as(rf & Lk).
destruct(entry2w s _ _ _ _ _ args body ls rt Lk C Entry)as(-> & P & Len & ->).
pose proof(reached_child _ _ _ _ _ _ At(enter_child _ _ _ _ _ _ _ Here Entry))as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(sl_store_bound _ u 0 P Len de dv dst v Me
ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(intros y shape0 argv tl st Within;
destruct(initialized_allocation_room input ctxt initial k y shape0 argv tl st Decls
(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ Re(lreach_reached _ _ _ _ Within))))
as(hp & Ptr & _ & Hi & _);exists hp;split;[exact Ptr|split;[lia|exact Hi]])
Inside D V)as(_ & Below & Scalar).
apply flatten_one;[exact Scalar|intro E;subst addr;change(w2n heap_limit)with scratchStart in Below;lia].
Qed.
End Qz1ff8.

Module Qz1ff9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz256 Qzf Qz1d0 Qz1dd Qz1e3 Qz30c Qz466 Qz468 Qz872 Qz788 Qz259 Qz3ba Qz248 Qz463 Qz469 Qz30f Qz46c.
Open Scope N_scope.
Import Qz873 Qz869 Qz870.
Import Qz9e Qz100f Qz15.
Definition parser_alloc_site(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example parser_outside_arena_writers:
forallb(excluded_entry parser_alloc_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem depth_parser_order {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->
reached depth_prepare en allocate_and_save st ->scratch_order cap(globals st).
Proof.
intros Code Init To.
assert(Prior:before_depth_marks en cap 0).
{ intros u sh tail At _;exact(depth_reached_order en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached depth_prepare en p s ->
(directly_safe p /\scratch_order cap(globals s)) \/excludes_site parser_alloc_site arena_family p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(depth_child_order en cap 0 Code Prior _ _ _ _ Path Safe Range H (N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body parser_alloc_site arena_family parser_outside_arena_writers _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step parser_alloc_site arena_family parser_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_ & Good)|Bad];[exact Good|].
pose proof(excluded_reach _ _ parser_outside_arena_writers _ st _ st (path_code _ _ Code _ _ To) Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.
End Qz1ff9.

Module Qz1ffa.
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
Import Qz19d Qz2c1 Qz2e9 Qz1a0 Qz1192 Qz309 Qz9b Qz1ee Qzb Qzd Qzf Qz1d0 Qz30f Qz1dd Qz94 Qz99 Qz8a Qz9d Qz15 Qzb0.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz1c96 Qz96 Qz85f Qz255 Qz377 Qz993 Qz26 Qz1e2 Qz12dc.
Local Opaque guestAst guest_table.


Import lemmas.
Import Qz1ca2 Qz1193 Qz1ca3 Qz1c9f Qz79f Qz1e3 Qz1029 Qz125c Qz169d Qz169b Qz16f2 Qz16f3.

Import Qz1ca4 Qz1ca5 Qz1ca6 Qz1ca1 Qz85d Qz860 Qz84f Qz850 Qz852 Qz2ef Qz2da Qz45f Qz85a Qz85c Qz1e.

Import Qz1ca7 Qz1caa Qz1ca0.

Import Qz1cab Qz16fb Qz1038 Qz16c8.
Definition code_h_tail:=match code_root with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition code_eq_tail:=match code_h_tail with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition code_slice_tail:=match code_eq_tail with Seq(If _(DecCall _ _ _ _ tail)_)_=>tail|_=>Skip end.
Definition code_account_tail:=match code_eq_tail with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition code_offset (k:varname)(i:N):exp 64:=Op asm.Add[Var Local k;Const(n2w i)].
Lemma code_offset_dst {F}(s:state 64 F) k i hp dst:has_word s k hp ->
eval s(code_offset k i)=Some(ValWord dst) ->dst=(hp+n2w i)%w.
Proof. intros H E;cbn[code_offset eval extra.OPT_MMAP]in E;rewrite H in E;cbn in E;
rewrite (proj1 WORD_ADD_0)in E;now injection E. Qed.

Theorem set_code_lexical_store input ctxt s0 k en u de dv dst v addr src n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start code_root en ->has_word en(strlit "code")src ->has_word en(strlit "code_len")n ->
scratchStart<=w2n addr ->lreach code_root en(Store de dv)u ->eval u de=Some(ValWord dst) ->
eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin Src Len High L Dest Value.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(SrcU:has_word u(strlit "code")src)by(unfold has_word;rewrite(lreach_lkeep (strlit "code") code_root en _ u eq_refl L);exact Src).
assert(LenU:has_word u(strlit "code_len")n)by(unfold has_word;rewrite(lreach_lkeep (strlit "code_len") code_root en _ u eq_refl L);exact Len).
change(lreach(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]code_h_tail)en(Store de dv)u)in L.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(b & ls & rt & h & z & Entry & Run & Sh & Got & L)];[discriminate Eq|].
destruct(shape_word h Sh)as[hp ->].
set(x:=set_var(strlit "h")(ValWord hp)(set_locals(locals en)z))in *.
assert(HU:has_word u(strlit "h")hp).
{ unfold has_word;rewrite(lreach_lkeep (strlit "h") code_h_tail x _ u eq_refl L);unfold x;cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
assert(To:reached Qz15.entry_call start code_h_tail x)by
exact(reached_child _ _ _ _ _ _ Origin(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh Got)).
cbn[code_h_tail code_root function_body guestFn_set_code]in L;fold code_eq_tail in L.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(y & Hash & L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ To(seq_right_run _ _ _ _ Hash))as Mid.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(b1 & ls1 & rt1 & eq & z1 & E1 & R1 & Sh1 & Got1 & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Mid(continuation_run _ _ _ _ _ _ _ _ _ _ _ E1 R1 Sh1 Got1))as ToEq.
set(x1:=set_var(strlit "eq")eq(set_locals(locals y)z1))in *.
cbn[code_eq_tail code_h_tail code_root function_body guestFn_set_code]in L;fold code_slice_tail code_account_tail in L.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(y2 & Cond & L)]];[discriminate Eq| |].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_left_run _ _ _))as IfAt.
apply lreach_if_inv in L;destruct L as[[Eq _]|(w & Guard & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ IfAt(branch_run _ _ _ _ _ Guard))as Alloc.
destruct(negb(bool_decide(w=n2w 0)))eqn:Choose in Alloc,L;[|sfree L].
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(bs & lsl & rts & sl & zs & Es & Rs & _ & _ & L)];[discriminate Eq|].
destruct(bounded_heap_room x1(n2w 16)addr(path_code _ _ C0 _ _ Alloc)
(initialized_allocation_room input ctxt s0 k _ _ _ _ _ D Alloc)High _ _ _ _ _ Es Rs)
as(base & -> & Bound & Apart).
assert(Sl:has_word u(strlit "sl")base).
{ unfold has_word;rewrite(lreach_lkeep (strlit "sl") code_slice_tail _ _ u eq_refl L);
cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
unfold code_slice_tail in L;apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(y3 & _ & L)]];[discriminate Eq| |].
+ destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & _).
change(FLOOKUP(locals u)(strlit "sl")=Some(ValWord dst))in Dest;rewrite Sl in Dest;injection Dest as <-.
change(FLOOKUP(locals u)(strlit "code")=Some v)in Value;rewrite SrcU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|change(w2n(n2w 16:word 64))with 16 in Apart;intro E;subst;lia].
+ apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(last & _ & L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & _).
pose proof(code_offset_dst u _ 8 base dst Sl Dest)as ->.
change(FLOOKUP(locals u)(strlit "code_len")=Some v)in Value;rewrite LenU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;change(w2n(n2w 16:word 64))with 16 in Bound,Apart;
rewrite frame_slot_offset in Apart by lia;lia].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_right_run _ _ _ _ Cond))as Acc.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(ba & la & ra & va & za & Ea & Ra & Sha & Gota & L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Acc(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ea Ra Sha Gota))as Tail.
unfold code_account_tail in L;apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(after & Copy & L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Cp.
destruct(initialized_copy_local_account input ctxt s0 k (strlit "a") _ after addr D Cp
(path_code _ _ C0 _ _ Cp) High Copy)as(base & A & Bound & _).
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(last & _ & L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
pose proof(code_offset_dst _ _ 48 base dst A Dest)as ->.
change(FLOOKUP(locals after)(strlit "h")=Some v)in Value;rewrite HU in Value;injection Value as <-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;rewrite frame_slot_offset in High by(change scratchStart with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qz1ffa.

Module Qz1ffb.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fe7 Qz1fe0 Qz13d4 Qz13d3 Qz87a Qz111c Qz777 Qz13cc Qz1eec Qz1ee8 Qz1feb Qz1ca6 Qz1eeb Qz1ff1 Qz1ff2 Qz782 Qz1fea Qz1ff3 Qz783 Qz13e8 Qz1b7f Qz1fef Qz139 Qz11c Qz11d Qz15 Qz0 Qz1308 Qz130b Qz12f2 Qzcf0 Qz87e Qz45f Qz26 Qz1e Qzd Qzf Qz1d0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst baselineSubmission with_budget.
Import Qz30f Qz3ba Qz13c3 Qz13c4 Qz85c Qz787 Qz12c Qz15 Qz1ff5 Qz1ca6 Qz1fea Qz85e Qz861 Qz1b40 Qz4f8 Qz782 Qzd9f Qz96 Qz789 Qz136 Qzb4 Qz3c6 Qz255 Qz487 Qz1e3 Qz1dd Qz1d0 Qzb Qz2d0 Qz2df.
Import finite_map.
Import Qz1ff7 Qz1ff6 Qz1ff8 Qz9e Qz100f Qz1c Qz342 Qz991 Qz98c Qz2ef.
Import Qz1ff9 Qz870 Qz788 Qz990 Qz1e2 Qz12dc.
Example slice_descriptor_marks:forallb slice_descriptor_store slice_stores=true.
Proof. reflexivity. Qed.
Import Qz1ca7 Qz1ca4 Qz1cab Qz1ca0 Qz1ffa.
Import Qz1dc3 Qz1dc5 Qz1dd7 Qz1dd6 Qz1700 Qz1e1e Qz1c9c.
Definition authorization_writer_site {F} site f b (en:state 64 F) addr:=
f<>strlit "decode_account_from_leaf" ->if bool_decide(f=strlit "increment_nonce") then journal_table_layouts (function_body guestFn_increment_nonce) en
else if bool_decide(f=strlit "set_code") then journal_table_layouts code_root en
else if bool_decide(f=strlit "htab_set") then sender_setter site=false ->recipient_setter site=false ->exists hp r,set_ready en hp r
else if bool_decide(f=strlit "recover_authority") then True else table_writes_separate b en addr.

Lemma cursor_order_for {F}(start en:state 64 F) rec cap:
panSem.code start=guest_table ->reached Qz15.entry_call start depth_prepare en ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=cap ->
scratch_order cap(globals en).
Proof.
intros C Depth Cur Bound;destruct(reached_depth_record_order _ _ C Depth)as(_ & actual & Name & fp & sp & Fp & Sp & Range).
rewrite Cur in Name;injection Name as <-;exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.

Theorem decoder_at_depth_writes input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start depth_prepare en ->reached depth_prepare en site s ->
calls_here site(strlit "decode_account_from_leaf")args ->Qz1d0.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Within Here Enter Floor Order.
pose proof(reached_trans _ _ _ _ _ _ Depth Within)as At.
apply(decoder_from_rlp_stores input ctxt s0 k site s args b ls rt addr D At Here Enter Floor).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(decoder_parser_sites_sound (set_locals ls(dec_clock s)) addr (proj1 Ms));split.
- intros x Push;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) decoder_code L)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Within Here Enter)as Inside.
destruct(depth_parser_order en x (w2n addr)(Qz1dd.path_code _ _ (proj1 M) _ _ Depth) Order
(reached_trans _ _ _ _ _ _ Inside Push))as(fp & sp & Fp & Sp & Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|split;[lia|right;lia]]].
- intros de dv u dst val Listed Visit Dest Value.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) decoder_code L)as ->.
exact(descriptor_store_misses_gap input ctxt s0 k decoder_body (set_locals ls(dec_clock s)) u de dv dst val addr D
(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter) Ms
eq_refl ((proj1(forallb_forall _ _))slice_descriptor_marks _ Listed) Visit Dest Value Floor).
Qed.
Example nonce_declaration:FLOOKUP guest_table(strlit "increment_nonce")=
Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem authorization_writer_sound input ctxt s0 k en entry site s f args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start depth_prepare en ->reached depth_prepare en deleg_body entry ->reached deleg_body entry site s ->
calls_here site f args ->Qz1d0.entry_call s f args b ls rt ->
scratchStart<=w2n addr ->scratch_order(w2n addr)(globals en) ->
authorization_writer_site site f b (set_locals ls(dec_clock s))addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Deleg Local Here Enter High Order Sites.
pose proof(reached_trans _ _ _ _ _ _ Deleg Local)as Within.
destruct(decide(f=strlit "decode_account_from_leaf"))as[->|Diff].
{ exact(decoder_at_depth_writes input ctxt s0 k en site s args b ls rt addr D Depth Within Here Enter High Order). }
specialize(Sites Diff);assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as Root.
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Eq in Sites.
2:{ destruct(bool_decide(f=strlit "set_code"))eqn:Sc in Sites.
2:{ destruct(bool_decide(f=strlit "htab_set"))eqn:S in Sites.
2:{ destruct(bool_decide(f=strlit "recover_authority"))eqn:Rec in Sites;[|exact Sites].
apply bool_decide_spec in Rec;subst f;pose proof(reached_trans _ _ _ _ _ _ Root Local)as At.
assert(Fn:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(ra_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (Qz1dd.path_code _ _ C _ _ At) Fn Look)as ->.
exact(initialized_recovery_writes input ctxt s0 k _ addr D (entry_reached _ _ _ _ _ _ _ _ _ At Here Enter) High). }
apply bool_decide_spec in S;subst f;apply(initialized_high_insertion input ctxt s0 k s args b ls rt addr D Enter
(entry_reached _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Local) Here Enter) High).
destruct(sender_setter site)eqn:Mark;[exact(sender_setter_ready input ctxt s0 k entry site s args b ls rt D Root Local Mark Here Enter)|].
destruct(recipient_setter site)eqn:Rec;[exact(recipient_setter_ready input ctxt s0 k entry site s args b ls rt D Root Local Rec Here Enter)|exact(Sites eq_refl eq_refl)]. }
apply bool_decide_spec in Sc;subst f.
destruct(delegation_set_code_entry entry s site args b ls rt
(Qz1dd.path_code _ _ C _ _ Root) Local Here Enter)as(-> & src & n & Src & Len & Small).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(code_update_writes input ctxt s0 k entry _ n addr D Root Inside Len Small High).
{ split;[exact(initialized_journal_sites input ctxt s0 k code_root _ addr D (reached_trans _ _ _ _ _ _ Root Inside) High Sites)|intros de dv u dst v;exact(set_code_lexical_store input ctxt s0 k _ u de dv dst v addr src n
D (reached_trans _ _ _ _ _ _ Root Inside) Src Len High)]. }
intros q u xs body loc sh Visit Call E.
exact(decoder_at_depth_writes input ctxt s0 k en q u xs body loc sh addr D Depth
(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit)) Call E High Order). }
apply bool_decide_spec in Eq;subst f.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _
(Qz1dd.path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Root Local)) nonce_declaration L)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(initialized_nonce_writes input ctxt s0 k _ addr D (reached_trans _ _ _ _ _ _ Root Inside) High).
apply(nonce_journal_writers input ctxt s0 k entry _ addr D Root Inside High
(initialized_journal_sites input ctxt s0 k (function_body guestFn_increment_nonce) _ addr D
(reached_trans _ _ _ _ _ _ Root Inside) High Sites)).
intros q u xs body loc sh Visit Call E.
exact(decoder_at_depth_writes input ctxt s0 k en q u xs body loc sh addr D Depth
(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit)) Call E High Order).
Qed.
End Qz1ffb.

Module Qz1ffc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qz1f78 Qz1f79 Qz85b Qz257 Qz37d Qzd9f Qza1 Qz136 Qz4f8 Qz1ef2 Qz1dda Qz1dd7 Qz1ffb Qz1dc3 Qz1dc5 Qz85c Qz1dcc Qz1e3 Qz1d0 Qz30f Qz1dd Qz15 Qz861 Qz12dc Qz1ca0 Qz1ca4 Qz1e Qzf Qzd Qz1ca7 Qz2ef Qz45f Qz26 Qz777 Qz1e2 Qz3ba Qz12c Qz85a Qz1e1e Qz1c9c.
Open Scope N_scope.
Local Opaque evaluate.

Theorem layout_writer_sites {F}(en:state 64 F):
code en=guest_table ->journal_table_layouts deleg_body en ->
forall site s f args b ls rt,reached deleg_body en site s ->calls_here site f args ->
delegation_unproved f=true ->f<>strlit "keccak256" ->Qz1d0.entry_call s f args b ls rt ->
forall addr,authorization_writer_site site f b(set_locals ls(dec_clock s))addr.
Proof.
intros C Layout site s f args b ls rt Visit Here Class Diff Enter addr.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Inside.
assert(Child:journal_table_layouts b(set_locals ls(dec_clock s))).
{ intros q u g xs body loc sh L H K E;exact(Layout _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Inside L)H K E). }
unfold delegation_unproved in Class;apply existsb_exists in Class as(g & InG & Eq);apply bool_decide_spec in Eq;subst g.
cbn[List.map]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- intros _ _ _;exact(Layout site s _ args b ls rt Visit Here eq_refl Enter).
- intros _;exact Logic.I.
- intros _;destruct(delegation_set_code_entry _ _ _ _ _ _ _ C Visit Here Enter)as(-> & _);exact Child.
- intros _;pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _
(path_code _ _ C _ _ Visit) nonce_declaration L)as ->;exact Child.
- intros FalseEq;contradiction.
- contradiction.
Qed.

Import Qz875 Qz873 Qzaf Qz98a.
End Qz1ffc.

Module Qz1ffd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz96 Qz86f Qz1f78 Qz18dd Qzf20 Qz34e Qz2c4 Qz257 Qzddd Qz7ca Qz9f4 Qzdde Qz12c Qz2e4 Qz1d0 Qz1dd Qz15 Qza1 Qz1e Qzf Qzd Qz2ef Qz34c Qz1d6 Qz1a0 Qz9c Qz9b Qz26 Qzb.
Import Qz45f Qz9eb Qzaf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem opened_recipient_words input ctxt s0 k o ls rt t child (depth:state 64 HostMemory.HostMemory) lower msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start root_open o ->
Qz1d0.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->memory_globals depth=memory_globals t ->has_word o(strlit "msg")msg ->
depth_recipient_words o msg ->
gas_cell depth child 112=Word msg /\depth_recipient_words depth msg.
Proof.
intros D start U P Ro Enter Run Time Same Arg (key & hp & H & Sized & Base & End & Slot).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
set(en:=set_locals ls(dec_clock o))in *.
assert(V:reached Qz15.entry_call start frame_open_body en).
{ eapply reached_child;[exact Ro|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
pose proof(opening_uses_clock en t _ Run)as Step.
destruct(opening_entry_arenas start en (lower+1) Map (declaration_base _ _ _ D) U P V ltac:(lia))
as(h & fp & sp & (Ptr & _) & _ & Cap & _).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord h))in Ptr.
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(opened_root_heap_words input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Arg ltac:(lia))as(Field & Keep).
assert(C:code o=guest_table)by exact(path_code Qz15.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Ro).
pose proof(run_keeps_key _ _ opening_heap_table (frame_open_body,set_locals ls(dec_clock o)) C opening_heap_check _ t Run)as Heap.
assert(M:memory depth=memory t)by exact(f_equal fst Same).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
split;[unfold gas_cell;rewrite M;exact Field|].
exists key,hp;split;[unfold heap_ptr_at;rewrite G,Heap;exact H|].
split;[exact Sized|split;[exact Base|split;[exact End|]]].
unfold gas_cell;rewrite M,Keep;[exact Slot|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz1ffd.

Module Qz1ffe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz86f Qz1f78 Qz18dd Qzf20 Qz34e Qz2c4 Qz257 Qzddd Qz7ca Qz9f4 Qzdde Qz12c Qz2e4 Qz1d0 Qz1dd Qz15 Qza1 Qz1e Qzf Qzd Qz2ef Qz34c Qz1d6 Qz1a0 Qz9c Qz9b Qz26 Qzb.
Import Qz17e9 Qz348 Qz45f Qz4b1 Qz96 Qz351 Qz1db Qzd9b Qzde0 Qz4b2 Qzd9c Qzde4 Qz353 Qzaf Qz4b6 Qz350.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_route_open_empty input ctxt s0 k sc e w (o:state 64 HostMemory.HostMemory) msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start system_route sc ->lower<=clock sc ->has_word sc(strlit "m")msg ->
reached Qz15.entry_call start route_body e ->has_word e(strlit "msg")msg ->memory_globals e=memory_globals sc ->
follows_route to_ordinary route_body e (plain_route(strlit "process_message")) w ->memory o=memory w ->
exists te,empty_message o msg te.
Proof.
intros D start U P Rc Time Mc Re Me Same Route MemO.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(system_message_target start sc msg lower M (declaration_base _ _ _ D) Rc U P Time Mc)as(ptr & _ & Region & Field).
destruct(system_message_authorization input ctxt s0 k sc msg lower D Rc U P Time Mc)as(te & _ & TEnd & MEnd & E & Z).
assert(Gl:globals e=globals sc)by exact(f_equal snd Same).
assert(Mem:memory e=memory sc)by exact(f_equal fst Same).
pose proof(region_globals sc e msg Gl Region)as Reg.
assert(C:code e=guest_table)by exact(path_code _ _ (proj1 M) _ _ Re).
change(follows_route(out_path++[seq_first;conditional_no])route_body e (plain_route(strlit "process_message"))w)in Route.
destruct(follows_app _ _ _ _ _ _ Route)as(r & mid & Pre & Tail).
assert(Cell:gas_cell e msg 24=Word ptr)by(unfold gas_cell;rewrite Mem;exact Field).
destruct(output_prefix_target e mid r msg ptr C Me Reg Cell Pre)as(-> & _).
pose proof(route_tail_state _ _ _ Tail)as ->.
destruct Reg as(hp & fp & sp & Ptr & Ord & Ext).
destruct(output_prefix_heap e mid route_site hp fp sp C Ptr Ord Pre)as(_ & _ & _ & Keep).
exists te;split;[exact MEnd|split;[exact TEnd|]].
split;unfold gas_cell;rewrite MemO,Keep,Mem;[exact E|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|exact Z|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qz1ffe.

Module Qz1fff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz86f Qz1f78 Qz18dd Qzf20 Qz34e Qz2c4 Qz257 Qzddd Qz7ca Qz9f4 Qzdde Qz12c Qz2e4 Qz1d0 Qz1dd Qz15 Qza1 Qz1e Qzf Qzd Qz2ef Qz34c Qz1d6 Qz1a0 Qz9c Qz9b Qz26 Qzb.
Import Qz17e9 Qz45f Qz4b1 Qz96 Qz351 Qz1db Qzd9b Qzde0 Qz4b2 Qzd9c Qzde4 Qz353 Qzaf Qz4b6 Qz350.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1ffe Qz17f0 Qz9e9 Qz8d2 Qz30c.
Definition ordinary_open_origin {F}(start o:state 64 F)msg:=exists en w,
reached process_body en root_open o /\memory_globals o=memory_globals w /\
((reached Qz15.entry_call start create_route w /\has_word w(strlit "msg")msg /\reached create_route w process_body en) \/
(exists sc e,reached Qz15.entry_call start invoke_message sc /\has_word sc(strlit "m")msg /\
reached invoke_message sc route_body e /\has_word e(strlit "msg")msg /\memory_globals e=memory_globals sc /\
follows_route to_ordinary route_body e(plain_route(strlit "process_message"))w /\
reached(plain_route(strlit "process_message"))w process_body en)).
Theorem root_open_recipient_origin input ctxt s0 k o msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start root_open o ->lower<=clock o ->has_word o(strlit "msg")msg ->
(exists te,empty_message o msg te) \/ordinary_open_origin start o msg.
Proof.
intros D start U P Ro Time Omsg.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(reached_root_message_path start o msg C Ro Omsg)as(en & Ren & Men & Gen & Path).
destruct(recover_caller_path _ _ _ _ _ start en process_callers C Ren)as(site & w & m & I & Rw & Mw & Me & Gw & Pw).
unfold has_word in Me,Men;rewrite Men in Me;injection Me as <-.
assert(Data:memory_globals o=memory_globals w)by exact(eq_trans Gen Gw).
destruct I as[<-|[<-|[]]];[right;exists en,w;split;[exact Path|split;[exact Data|left;auto]]|].
destruct(recover_route _ _ _ _ start w ordinary_route_checked C Rw)as(e & Re & Route).
destruct(recover_caller_path _ _ _ _ _ start e route_callers C Re)as(c & sc & m & I & Rc & Mc & Msg & Gc & Pc).
pose proof(routed_local _ _ _ _ (strlit "msg") e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(path_code _ _ C _ _ Re)Route)as L.
unfold has_word in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- left;apply(system_route_open_empty input ctxt s0 k sc e w o _ lower D U P Rc);[|exact Mc|exact Re|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(lexical_reached _ _ _ _ _ _ _ (reached_root _ _)Route)as Steps.
pose proof(path_clock_bound _ _ _ _ Pc);pose proof(path_clock_bound _ _ _ _ Steps);
pose proof(path_clock_bound _ _ _ _ Pw);pose proof(path_clock_bound _ _ _ _ Path);lia.
- right;exists en,w;split;[exact Path|split;[exact Data|right;exists sc,e;auto 8]].
Qed.
End Qz1fff.
